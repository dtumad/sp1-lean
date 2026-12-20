module

public import SP1Clean.Export.BootSlots
public import SP1Clean.Circuits.Channels.FinalMemoryBoundary
public import SP1Clean.FormalModel.Contracts.FinalMemoryChange
public import SP1Clean.Semantics.Memory.PatchIntervals

/-! # Authenticate outgoing memory in the physical slot assignment

The two ordered finalizers publish a tagged final-value receipt from their native
cells. Extract its complete word and activity from the installed expressions.
The resulting assertion takes the sparse opening and the same field vector as
the native row checks. It has no independent input for either finalizer's messages.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateFinalMemory
open Circuit Air.Flat Semantics Channels FinalMemoryChange

private def interval (r : MemoryIntervalRow SP1Field) : MemoryInterval :=
  ⟨Word.toNat r.lower, Word.toNat r.upper, BitVec.ofNat 8 r.value.val⟩

/-- Check the actual target RAM membership payload against the source and decoded private words.
The encode-back check rejects aliases in any endpoint limb or the byte value. -/
def checkRamRow (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) (r : MemoryIntervalRow SP1Field) : Bool :=
  let run := interval r
  decide (run.encode = r) && s.checkInterval (2 ^ 48) es run

/-- This sparse query agrees exactly with the installed slot-97 provider, including maximal
zero-filled gaps. It does not enumerate the reconstructed target's interval table. -/
theorem checkRamRow_iff (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) (r : MemoryIntervalRow SP1Field) :
    checkRamRow s es r = true ↔
      (InitialMemoryLookup.membership (s.applyPatch es).memory (2 ^ 48) "sp1.native.target_memory").Spec r := by
  let m := (s.applyPatch es).memory
  change _ ↔ (m.fixedTable (2 ^ 48)).Spec r
  rw [m.fixedTable_spec]
  simp only [checkRamRow, Bool.and_eq_true, decide_eq_true_eq, MemorySnapshot.checkInterval_iff]
  constructor
  · rintro ⟨same, member⟩
    exact ⟨_, member, same⟩
  · rintro ⟨run, member, rfl⟩
    obtain ⟨lo, hi⟩ := m.intervals_bounds _ _ member
    obtain ⟨lower, upper⟩ := run.encode_endpoints (p := SP1Prime) (by omega) (by omega)
    have byte : ((run.value.toNat : SP1Field)).val = run.value.toNat := ZMod.val_natCast_of_lt (by
      exact run.value.isLt.trans (by decide : 2 ^ 8 < SP1Prime))
    have equal : interval (run.encode (p := SP1Prime)) = run := by
      unfold interval
      rw [lower, upper]
      change MemoryInterval.mk run.lower run.upper (BitVec.ofNat 8 ((run.value.toNat : SP1Field)).val) = run
      rw [byte]
      simp
    rw [equal]
    exact ⟨rfl, member⟩

/-- A signed publication consumes an eligible interval only at nonzero multiplicity. -/
@[expose] def checkRamPort (s : MemorySnapshot) (es : List (MemLoc × BitVec 64))
    (entry : StaticTable.Entry MemoryIntervalRow SP1Field) (weight : SP1Field) : Bool :=
  weight == 0 || (entry.eligible == 1 && checkRamRow s es entry.payload)

/-- Every funded interval can be routed to an actual eligible physical provider row,
with its full payload and original eligibility tag. A zero-weight port needs no routing. -/
theorem checkRamPort_iff (s : MemorySnapshot) (es : List (MemLoc × BitVec 64))
    (e : StaticTable.Entry MemoryIntervalRow SP1Field) (weight : SP1Field) :
    let t := InitialMemoryLookup.membership (p := SP1Prime) (s.applyPatch es).memory (2 ^ 48) "sp1.native.target_memory"
    checkRamPort s es e weight = true ↔ weight = 0 ∨
      ∃ i : Fin t.height, t.fixedEntry i.val = e ∧ e.eligible = 1 := by
  intro t
  simp only [checkRamPort, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, checkRamRow_iff]
  apply or_congr_right
  change (e.eligible = 1 ∧ t.Spec e.payload) ↔ _
  rw [t.spec_iff_fixedEntry]
  constructor
  · rintro ⟨on, i, row, used⟩
    exact ⟨i, by cases h : t.fixedEntry i.val; cases e; simp_all, on⟩
  · rintro ⟨i, eq, on⟩
    exact ⟨on, i, congrArg StaticTable.Entry.payload eq, (congrArg StaticTable.Entry.eligible eq).trans on⟩

/-- Use the only push on the per-kind final-value channel. The port must carry
a complete Memory message in the upstream declared field order. -/
@[expose] def port? (c : Component SP1Field) (ram : Bool) : Option (Var Entry SP1Field) := do
  let [i] := c.operations.interactions.filter (fun i =>
    i.channel.name == (FinalMemoryValue.channel (p := SP1Prime) ram).name) | none
  guard (i.direction == .push)
  if sizeOk : i.channel.arity = size MemoryMsg then
    let record := fromElements (M := MemoryMsg) (i.msg.cast sizeOk)
    some ((i.mult,key ram record),record.value)
  else none

/-- Retain all physical rows, gating the original activity by public-capacity occupancy. -/
@[expose] def receipts (b : SlotEnsemble.Block SP1Field) (port : Var Entry SP1Field) : Var (Opening b.capacity) SP1Field :=
  Vector.ofFn fun i =>
    let entry := SlotEnsemble.rebind (I := Entry) port b.input.2[i.val]
    ((b.input.1[i.val] * entry.1.1,entry.1.2),entry.2)

/-- A wired slot reads precisely the relative port expressions at that row's cells. -/
theorem receipts_at (b : SlotEnsemble.Block SP1Field) (port : Var Entry SP1Field) (env : Environment SP1Field)
    (i : Fin b.capacity) :
    let x := eval (Environment.fromArray (eval env b.input.2[i.val]).toArray (.empty _)) port
    Vector.get (α := Entry SP1Field) (eval env (receipts b port)) i = ((env b.input.1[i.val] * x.1.1,x.1.2),x.2) := by
  intro x
  rw [Vector.get_eq_getElem, ← getElem_eval_vector (α := Entry)]
  simp only [receipts, Vector.getElem_ofFn, x, circuit_norm]
  have h := SlotEnsemble.eval_rebind (I := Entry) env port b.input.2[i.val]
  simp only [circuit_norm, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (congrArg (env b.input.1[i.val] * ·) h.1.1) h.1.2) h.2

/-- Locate the native final-value port on both blocks and concatenate their rows. -/
@[expose] def wires? (regs ram : SlotEnsemble.Block SP1Field) : Option (Var (Opening (regs.capacity + ram.capacity)) SP1Field) := do
  let rp ← port? regs.component false
  let mp ← port? ram.component true
  return (receipts regs rp).append (receipts ram mp)

/-- A private memory opening paired with the physical slot assignment. -/
abbrev Input (changes width : Nat) := ProvablePair (Opening changes) (fields width)

/-- Install these ports on a shared physical assignment of a given public width. -/
@[expose] def circuit (s : MemorySnapshot) (n width : Nat) {m : Nat} (wires : Var (Opening m) SP1Field) :
    FormalAssertion SP1Field (Input n width) :=
  (boundaryCircuit s n m).contramap (J := Input n width)
    (fun x => (x.1,SlotEnsemble.rebind (I := Opening m) wires x.2))
    (fun x => (x.1,eval (Environment.fromArray x.2.toArray (.empty _)) wires))
    (fun env x => by
      simp only [circuit_norm, Prod.mk.injEq, true_and]
      exact SlotEnsemble.eval_rebind env wires x.2)

theorem spec_iff (s : MemorySnapshot) {n width m : Nat} (wires : Var (Opening m) SP1Field) (x : Input n width SP1Field) :
    (circuit s n width wires).Spec x ↔
      Agrees s x.1.toList (eval (Environment.fromArray x.2.toArray (.empty _)) wires).toList :=
  boundaryCircuit_spec s _

/-- Any accepted physical assignment authenticates the decoded target against its own finalizers. -/
theorem checkFinal (s : MemorySnapshot) {n width m : Nat} (wires : Var (Opening m) SP1Field) (x : Input n width SP1Field)
    (ok : (circuit s n width wires).Spec x) :
    s.checkFinal (s.applyPatch (x.1.toList.filterMap decodeSlot))
      (nativeRecords (eval (Environment.fromArray x.2.toArray (.empty _)) wires).toList) = true :=
  checkFinal_of_agrees s _ _ ((spec_iff s wires x).mp ok)

theorem circuit_assumptions (s : MemorySnapshot) {n width m : Nat} (wires : Var (Opening m) SP1Field)
    (x : Input n width SP1Field) : (circuit s n width wires).Assumptions x :=
  boundaryCircuit_assumptions s _

/-- An honest opening passes on the physical cells that publish its bounded native final records. -/
theorem spec_of_checkFinal (s t : MemorySnapshot) {n width m : Nat} (wires : Var (Opening m) SP1Field)
    (cells : Vector SP1Field width) {slots} (opened : s.openPatch? t n = some slots)
    (receipts : Vector (Option (MemLoc × BitVec 64)) m)
    (published : ∀ r : Entry SP1Field, r.1.1 ≠ 0 →
      (r ∈ (eval (Environment.fromArray cells.toArray (.empty _)) wires).toList ↔ r ∈ (receipts.map encodeSlot).toList))
    (checked : s.checkFinal t (receipts.toList.filterMap id) = true)
    (bounded : ∀ r ∈ receipts.toList.filterMap id, r.1.busAddress < 2 ^ 48) :
    (circuit s n width wires).Spec (slots.map encodeSlot,cells) := by
  apply (spec_iff s wires _).mpr
  obtain ⟨read,cover⟩ := agrees_of_checkFinal (p := SP1Prime) s t opened receipts checked bounded
  exact ⟨fun r member on => read r ((published r on).mp member) on,
    fun e member on => (published _ one_ne_zero).mpr (cover e member on)⟩

/-- Public layout of the two published finalizer blocks in the same order as the native tables.
A compact caller starts at zero. The complete boot layout uses its actual offset. -/
@[expose] def blocks (offset regs ram : Nat) : SlotEnsemble.Block SP1Field × SlotEnsemble.Block SP1Field :=
  let reg := WriteSourceRegistry.publisher (p := SP1Prime) (.finalizer false)
  let mem := WriteSourceRegistry.publisher (p := SP1Prime) (.finalizer true)
  (⟨reg,regs,offset⟩,⟨mem,ram,offset + regs * (1+reg.width)⟩)

/-- Total fields through the end of a block. -/
@[expose] def blockEnd (b : SlotEnsemble.Block SP1Field) := b.offset + b.capacity * (1+b.component.width)

/-- Setup checks that both blocks fit and uses the relative operations of the supplied native components. -/
@[expose] def circuit? (s : MemorySnapshot) (n width : Nat) (regs ram : SlotEnsemble.Block SP1Field) :
    Option (FormalAssertion SP1Field (Input n width)) := do
  guard (blockEnd regs ≤ ram.offset && blockEnd ram ≤ width)
  let wires ← wires? regs ram
  return circuit s n width wires

open NativeShard NativeShard.SpatialReads

attribute [local irreducible] NativeShard.assembly Payload.assembly

/-- The whole-boot layout through the last finalizer. Only its three initial
memory tables depend on the source. All five component identities are public. -/
@[expose] def initialComponents (s : MemorySnapshot) : List (Component SP1Field) :=
  OrderedGaps.sourceIds.map (Soundness.OrderedMemoryGapProviders.component (p := SP1Prime) s) ++
    [WriteSourceRegistry.publisher (.finalizer false),WriteSourceRegistry.publisher (.finalizer true)]

private theorem spatial_at (ctx : InstalledAssembly.Context) (i : Fin 5) :
    (SpatialReads.assembly ctx).tables[i.val]? = (initialComponents ctx.source.sail.memorySnapshot)[i.val]? := by
  change ((OrderedGaps.assembly ctx).tables ++ _)[i.val]? = _
  rw [List.getElem?_append_left (by rw [OrderedGaps.table_count]; have := i.isLt; omega), OrderedGaps.boundary_layout]
  fin_cases i <;> rfl

attribute [local irreducible] SpatialReads.assembly OrderedGaps.assembly

private theorem component_at (ctx : InstalledAssembly.Context) (i : Fin 5) :
    (Payload.assembly ctx).tables[i.val]? = (initialComponents ctx.source.sail.memorySnapshot)[i.val]? := by
  have small := i.isLt
  have same (c : Component SP1Field) : Payload.decorate ctx i.val c = c := by fin_cases i <;> rfl
  rw [Payload.decorated_at ctx (by omega), Payload.retains ctx (by omega),
    HostResources.retains_spatial ctx (by omega) (by omega) (by omega) (by omega), spatial_at ctx i]
  cases (initialComponents ctx.source.sail.memorySnapshot)[i.val]? <;> simp [same]

private theorem tables_prefix (ctx : InstalledAssembly.Context) :
    (Payload.assembly ctx).tables.take 5 = initialComponents ctx.source.sail.memorySnapshot := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 5
  · rw [List.getElem?_take_of_lt hi]
    exact component_at ctx ⟨i,hi⟩
  · have len : (initialComponents ctx.source.sail.memorySnapshot).length = 5 := rfl
    rw [List.getElem?_eq_none (by simp only [List.length_take]; omega), List.getElem?_eq_none (by omega)]

private theorem layout_take (off : Nat) (xs : List (Component SP1Field × Nat)) (n : Nat) :
    (SlotEnsemble.layout off xs).take n = SlotEnsemble.layout off (xs.take n) := by
  induction xs generalizing off n with
  | nil => simp [SlotEnsemble.layout]
  | cons x xs ih => cases n <;> simp [SlotEnsemble.layout, ih]

/-- Public physical coordinates for the first five blocks. -/
@[expose] def bootLayout (s : MemorySnapshot) (caps : Vector Nat 130) : List (SlotEnsemble.Block SP1Field) :=
  SlotEnsemble.layout (size SP1PublicIO) ((initialComponents s).zip caps.toList)

private theorem take_zip_left {α : Type _} {β : Type _} (xs : List α) (ys : List β) (n : Nat) :
    (xs.zip ys).take n = (xs.take n).zip ys := by
  induction xs generalizing n ys with
  | nil => simp
  | cons x xs ih => cases n <;> cases ys <;> simp [ih]

/-- These are the same blocks the complete native slot verifier commits, for
every choice of private hint queue and outgoing machine state. -/
theorem installed_layout (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    (SlotEnsemble.blocks (Payload.assembly ctx) (BootExecution.capacities ctx caps)).take 5 =
      bootLayout ctx.source.sail.memorySnapshot caps := by
  rw [SlotEnsemble.blocks,layout_take,bootLayout,take_zip_left,tables_prefix]
  simp only [BootExecution.capacities, Vector.toList_cast]

/-- Install on the same assignment as the whole-boot verifier, with all component
code and offsets chosen from the public image and budgets before private execution. -/
@[expose] def bootCircuit? (c : FormalModel.BootClaim) (caps : Vector Nat 130) (n width : Nat) :=
  let bs := bootLayout c.image.memorySnapshot caps
  match bs[3]?, bs[4]? with
  | some regs, some ram => circuit? c.image.memorySnapshot n width regs ram
  | _, _ => none

end SP1Clean.Export.PrivateFinalMemory
