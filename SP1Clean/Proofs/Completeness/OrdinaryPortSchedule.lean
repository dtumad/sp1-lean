module

public import SP1Clean.Proofs.Completeness.OrdinaryRegisterLedger
public import SP1Clean.Proofs.Completeness.InstructionEvent

/-! # The RAM/C/B/A schedule of generated ordinary memory ports

Filtering the compiler's predecessor equality at the register/RAM address boundary recovers
both groups separately. The reversed register adapter's A/B/C index then yields exactly
the physical micro-time of each original stamped role.
-/

public section

open Clean

namespace SP1Clean.TraceGen.OrdinaryMemory

open Circuit Channels Semantics Machine LeanRV64D

/-- Select the single RAM role or the chronological register roles of the instruction. -/
@[expose] def atPort (ram : Bool) (ts : List StampedTouch) : List StampedTouch :=
  ts.filter fun t => decide (t.touch.slot = .ram) == ram

private theorem event_ram_large (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    {ram : MemoryEvent} (present : (RoutedEvent.mk id e).memoryEvent? = some ram) :
    32 ≤ (ramEntry ram).addr := by
  have lower : 2 ^ 16 ≤ ram.addr := by
    cases id <;> simp only [RoutedEvent.memoryEvent?, reduceCtorEq] at present
    all_goals cases Option.some.inj present
    all_goals first | exact valid.1.addr_ge | exact valid.addr_ge
  change 32 ≤ ram.addr / 8 * 8
  omega

private def entries (ram : Bool) (r : RoutedEvent) : List MemRecordEntry :=
  if ram then r.memoryEvent?.toList.map ramEntry else registerEntries r

private theorem filter_split (id : InstructionChipId) (e : id.Event) (valid : id.Valid e) (ram : Bool) :
    (RoutedEvent.mk id e).predecessors.filter (fun r => decide (32 ≤ r.addr) == ram) =
      entries ram ⟨id, e⟩ := by
  let r := RoutedEvent.mk id e
  have large (v : MemRecordEntry) (h : v ∈ r.memoryEvent?.toList.map ramEntry) : 32 ≤ v.addr := by
    obtain ⟨m, member, rfl⟩ := List.mem_map.mp h
    exact event_ram_large id e valid (Option.mem_toList.mp member)
  have small := registerEntries_small id e valid
  rw [split_predecessors, List.filter_append]
  cases ram
  · rw [List.filter_eq_nil_iff.mpr (fun x h => by simp [large x h]), List.nil_append]
    exact List.filter_eq_self.mpr (fun x h => by simp [(small x h).not_ge])
  · rw [(List.filter_eq_nil_iff (l := registerEntries _)).mpr (fun x h => by simp [(small x h).not_ge]), List.append_nil]
    exact List.filter_eq_self.mpr (fun x h => by simp [large x h])

/-- The optional RAM record and the full register list separately retain their exact stamped
occurrences, words and previous clocks. -/
theorem compiled_ports {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result)
    (valid : result.routed.id.Valid result.routed.event)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress) (ram : Bool) :
    (if ram then result.routed.memoryEvent?.toList.map ramEntry else registerEntries result.routed) =
      (atPort ram result.stamped).map operandPredecessor := by
  change entries ram result.routed = _
  rw [← filter_split result.routed.id result.routed.event valid ram]
  rw [compileInstructionEvent?_predecessors projected made, List.filter_map]
  congr 1
  apply List.filter_congr
  intro t h
  have member : t.touch ∈ result.plan :=
    (compileInstructionEvent?_stamped_touches made) ▸ List.mem_map_of_mem h
  have kind := (instructionAccessPlan_wellFormed (compileInstructionEvent?_accessPlan_generated projected made)).locKind _ member
  have legal := canonical t h
  have high : 32 ≤ (operandPredecessor t).addr ↔ t.touch.slot = .ram := by
    cases loc : t.touch.loc with
    | reg idx =>
      have low : idx.toNat < 32 := idx.isLt
      cases role : t.touch.slot <;> simp_all [AccessSlot.Accepts, operandPredecessor, MemLoc.busAddress]
    | ram cell =>
      cases role : t.touch.slot <;> simp_all [AccessSlot.Accepts, operandPredecessor, MemLoc.busAddress, MemLoc.CanonicalAddress]
  simp [high]

private theorem slot_shapes (i : instruction) :
    instructionAccessSlots i ∈ [[], [.opA], [.opB, .opA], [.opC, .opB, .opA], [.ram, .opB, .opA]] := by
  cases i <;> rename_i args <;> cases args <;> first
    | exact List.mem_cons_self
    | exact List.mem_cons_of_mem _ List.mem_cons_self
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Physical +1/RAM and +4,+3,+2/register output offsets recover exactly one event per
chronological stamped touch. -/
theorem port_order {α : Type} (f : StampedTouch → ℕ → α) (ts : List StampedTouch) {decoded : instruction}
    (slots : ts.map (fun t => t.touch.slot) = instructionAccessSlots decoded) :
    (((atPort true ts).map (fun t => f t 1)) ++
      (atPort false ts).reverse.zipIdx.map (fun (t, j) => f t (4 - j))).Perm
        (ts.map (fun t => f t t.touch.slot.recordOffset)) := by
  have possible := slot_shapes decoded
  rw [← slots] at possible
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.map_eq_nil_iff] at possible
  rcases possible with rfl | one | two | three | ram
  · exact .refl _
  all_goals
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at *
    repeat' obtain ⟨_, _, rfl, _, _⟩ := ‹∃ _ _, _ ∧ _ ∧ _›
    simp_all [atPort, List.zipIdx_cons, AccessSlot.recordOffset]
  all_goals first | exact List.Perm.swap _ _ [] | exact List.reverse_perm [f _ 2, f _ 3, f _ 4]

end SP1Clean.TraceGen.OrdinaryMemory
