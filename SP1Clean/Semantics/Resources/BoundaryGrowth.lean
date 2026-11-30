module

public import SP1Clean.Semantics.Resources.HostReceiptResources
public import SP1Clean.Semantics.Execution.ExecutionFrame

/-! # Growth of the complete boundary payload along an installed execution

An ordinary store touches at most eight byte addresses. A host write may touch many more,
but the installed handlers pay for every emitted byte by consuming incoming host payload.
The Sail output stays fixed throughout the same path. Local counts before and after
the actual write span give the exact change in live RAM and complete boundary payload.
-/

@[expose] public section

namespace SP1Clean.Semantics

open Machine Soundness.Target

/-- Count live bytes inside one write footprint, clipped to the represented Sail RAM. -/
def ExecutionState.liveBytesIn (state : ExecutionState) (base size : ℕ) : ℕ :=
  ((Finset.Ico base (base + size)).filter fun address =>
    address < NativeLayout.sailMemory.upper ∧ (state.sail.mem.get? address).any (· != 0) = true).card

/-- A write changes the global nonzero-byte count by exactly the difference of its
local after and before counts. Clearing a byte and overwriting a live byte are included. -/
theorem ExecutionState.memorySupport_balance {source target : ExecutionState} (base size : ℕ)
    (outside : ∀ address, address < base ∨ base + size ≤ address →
      target.sail.mem.get? address = source.sail.mem.get? address) :
    target.memorySupport.card + source.liveBytesIn base size =
      source.memorySupport.card + target.liveBytesIn base size := by
  classical
  let window := Finset.Ico base (base + size)
  have inside (state : ExecutionState) : state.liveBytesIn base size = (state.memorySupport ∩ window).card := by
    apply congrArg Finset.card
    ext address
    simp only [ExecutionState.memorySupport,Finset.mem_filter,Finset.mem_inter,Finset.mem_range]
    exact and_comm
  have same : target.memorySupport \ window = source.memorySupport \ window := by
    ext address
    by_cases member : address ∈ window
    · simp only [Finset.mem_sdiff,member,not_true_eq_false,and_false]
    · have beyond : address < base ∨ base + size ≤ address := by
        change address ∉ Finset.Ico base (base + size) at member
        rw [Finset.mem_Ico] at member
        omega
      simp only [Finset.mem_sdiff,ExecutionState.memorySupport,Finset.mem_filter,outside address beyond]
  rw [inside,inside]
  have after := Finset.card_sdiff_add_card_inter target.memorySupport window
  have before := Finset.card_sdiff_add_card_inter source.memorySupport window
  rw [same] at after
  omega

/-- A local live-byte count is at most the actual width of its span. -/
theorem ExecutionState.liveBytesIn_le (state : ExecutionState) (base size : ℕ) :
    state.liveBytesIn base size ≤ size := by
  unfold ExecutionState.liveBytesIn
  exact (Finset.card_filter_le ..).trans_eq (by simp)

private theorem ordinary_write_frame {source target : ExecutionState} {program : GuestProgram}
    {readOnly : ℕ → Bool} (configured : SailConfigured source.sail)
    (loaded : RomLoaded program source.sail) (normal : SailRetiresNormally source.sail target.sail)
    (permission : InstructionWrite.PermittedAt readOnly program source.sail) :
    ∃ base size, size ≤ 8 ∧ ∀ address, address < base ∨ base + size ≤ address →
      target.sail.mem.get? address = source.sail.mem.get? address := by
  obtain ⟨pc, word, decoded, atPc, fetched, decode, checked⟩ := permission
  obtain ⟨supported, routed⟩ := InstructionWrite.check_supported _ _ _ checked
  by_cases store : ∃ offset rs2 rs1 width, decoded = .STORE (offset, rs2, rs1, width)
  · obtain ⟨offset, rs2, rs1, width, rfl⟩ := store
    obtain ⟨base, observed, _⟩ := (InstructionWrite.check_store_iff _ _ _ _ _ _ supported).mp checked
    let start := (memoryEffectiveAddress base offset).toNat
    let mask (address : ℕ) := decide (address < start ∨ start + width.toNat ≤ address)
    have permitted : InstructionWrite.PermittedAt mask program source.sail := by
      refine ⟨pc, word, _, atPc, fetched, decode, (InstructionWrite.check_store_iff _ _ _ _ _ _ supported).mpr
        ⟨base, observed, ?_⟩⟩
      intro index bound
      change decide (start + index < start ∨ start + width.toNat ≤ start + index) = false
      exact decide_eq_false (by omega)
    refine ⟨start,width.toNat,?_,fun address beyond =>
      (Advance.ordinary_normal_frame configured loaded permitted normal).2 address (decide_eq_true beyond)⟩
    change storeWidthOK width = true at supported
    simp only [storeWidthOK,Bool.or_eq_true,beq_iff_eq] at supported
    rcases supported with ((rfl | rfl) | rfl) | rfl <;> decide
  · have permitted : InstructionWrite.PermittedAt (fun _ => true) program source.sail :=
      ⟨pc, word, decoded, atPc, fetched, decode, InstructionWrite.check_of_nonstore _ _ _ supported routed
        (fun _ _ _ _ same => store ⟨_, _, _, _, same⟩)⟩
    exact ⟨0,0,by decide,fun address _ =>
      (Advance.ordinary_normal_frame configured loaded permitted normal).2 address rfl⟩

/-- Every retirement has an actual framed write span. Ordinary rows touch at most eight
bytes and host rows touch at most the bytes emitted by the successful interpreter call. -/
theorem ExecutionStep.write_frame {policy : HostPolicy} {program : GuestProgram} {source target : ExecutionState}
    {event : ExecutionEvent} (step : ExecutionStep policy program source event target)
    (configured : SailConfigured source.sail) (loaded : RomLoaded program source.sail) :
    ∃ base size, size ≤ (if event.isOrdinary then 8 else source.eventResources policy event .writeBytes) ∧
      ∀ address, address < base ∨ base + size ≤ address → target.sail.mem.get? address = source.sail.mem.get? address := by
  cases step with
  | @ordinary target _ _ normal permission =>
    exact ordinary_write_frame (target := ⟨target,source.host,source.clock + ordinarySchedule.duration⟩)
      configured loaded normal permission
  | @syscall host target event success =>
    obtain ⟨pc,execution,_,_,ran,_,applied,_⟩ := HostState.step_observations success
    simp only [ExecutionEvent.isOrdinary_syscall,Bool.false_eq_true,↓reduceIte,ExecutionState.eventResources,
      HostState.eventResources,ran,HostState.executionResources]
    cases emitted : execution.effect.write with
    | none =>
      refine ⟨0,0,Nat.zero_le _,fun address _ => ?_⟩
      rw [applied]
      simp only [HostExecution.apply,HostEffect.applyMemory,emitted]
    | some write =>
      rw [HostExecution.writeByteCount_eq emitted]
      refine ⟨write.address,_,le_rfl,fun address beyond => ?_⟩
      rw [applied]
      simpa only [HostExecution.apply,HostEffect.applyMemory,emitted] using write.read_outside source.sail.mem address beyond

/-- Exact change in complete boundary payload from the real host states and the
old and new nonzero bytes in the retirement's write span. -/
theorem ExecutionStep.boundaryPayload_balance {policy : HostPolicy} {program : GuestProgram} {source target : ExecutionState}
    {event : ExecutionEvent} (step : ExecutionStep policy program source event target)
    (configured : SailConfigured source.sail) (loaded : RomLoaded program source.sail) :
    ∃ base size, size ≤ (if event.isOrdinary then 8 else source.eventResources policy event .writeBytes) ∧
      target.boundaryPayload + source.liveBytesIn base size + source.host.payloadCost =
        source.boundaryPayload + target.liveBytesIn base size + target.host.payloadCost := by
  obtain ⟨base,size,width,frame⟩ := step.write_frame configured loaded
  refine ⟨base,size,width,?_⟩
  have balance := ExecutionState.memorySupport_balance base size frame
  unfold ExecutionState.boundaryPayload
  rw [(step.sailFrame configured loaded).output]
  omega

/-- A real installed retirement increases the combined RAM, host and Sail output payload by
at most eight bytes for an ordinary instruction and zero for a host call. -/
theorem ExecutionStep.boundaryPayload_growth {includeVerify : Bool} {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {event : ExecutionEvent} (step : ExecutionStep policy program source event target)
    (allowed : HostReceiptProfile.event includeVerify event)
    (configured : SailConfigured source.sail) (loaded : RomLoaded program source.sail) :
    target.boundaryPayload ≤ source.boundaryPayload + (if event.isOrdinary then 8 else 0) := by
  obtain ⟨base,size,width,balance⟩ := step.boundaryPayload_balance configured loaded
  have live := (target.liveBytesIn_le base size).trans width
  have paid := HostReceiptProfile.writes_add_hostPayload_le (.cons step (.nil _))
    (fun e member => (List.mem_singleton.mp member) ▸ allowed)
  rw [executionResources_cons step,executionResources_nil] at paid
  simp only [ResourceUsage.combine,ResourceKind.cumulative,↓reduceIte,ExecutionState.resources,
    ResourceUsage.zero,Nat.zero_add,Nat.add_zero] at paid
  cases event <;> simp only [ExecutionEvent.isOrdinary_ordinary,ExecutionEvent.isOrdinary_syscall,
    Bool.false_eq_true,↓reduceIte] at live ⊢ <;> omega

/-- Every arbitrary-length installed segment pays for its peak and its outgoing boundary with
its incoming payload and at most eight bytes per actual ordinary retirement. -/
theorem ExecutionPath.boundaryPayload_growth {image : ProgramImage} (valid : image.Valid) {policy : HostPolicy}
    {source target : ExecutionState} {events : List ExecutionEvent}
    (path : ExecutionPath policy (image.toGuestProgram valid) source events target) {includeVerify : Bool}
    (allowed : ∀ e ∈ events, HostReceiptProfile.event includeVerify e)
    (protectsRom : ∀ address, image.readOnly address = true → policy.memory.readOnly address = true)
    (configured : SailConfigured source.sail) (loaded : RomLoaded (image.toGuestProgram valid) source.sail) :
    let ceiling := source.boundaryPayload + 8 * events.countP ExecutionEvent.isOrdinary
    target.boundaryPayload ≤ ceiling ∧
      executionResources policy (image.toGuestProgram valid) source events .boundaryBytes ≤ ceiling := by
  induction path with
  | nil => simp [ResourceUsage.zero]
  | @cons source middle target event events step _ ih =>
    have next := step.frame configured loaded
    have rom := image.romLoaded_of_readOnly valid
      (fun address selected => next.2 address (protectsRom address selected)) loaded
    obtain ⟨endpoint, suffix⟩ := ih (fun e mem => allowed e (List.mem_cons_of_mem _ mem)) next.1 rom
    have here := step.boundaryPayload_growth (allowed event (List.mem_cons_self ..)) configured loaded
    have noCharge : source.eventResources policy event .boundaryBytes = 0 := by
      cases event <;> simp only [ExecutionState.eventResources, HostState.eventResources]
      split <;> rfl
    rw [executionResources_cons step]
    simp only [List.countP_cons, ResourceUsage.combine, ResourceKind.cumulative, Bool.false_eq_true, ↓reduceIte,
      ExecutionState.resources, noCharge, Nat.max_zero, max_le_iff]
    cases yes : event.isOrdinary <;> simp only [yes, Bool.false_eq_true, ↓reduceIte] at here ⊢ <;> omega

end SP1Clean.Semantics
