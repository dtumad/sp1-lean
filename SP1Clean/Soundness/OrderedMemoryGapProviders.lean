module

public import SP1Clean.FormalModel.Contracts.OrderedMemoryGap
public import SP1Clean.Soundness.SnapshotMemoryEnsemble
public import ToClean.Air.HintIndexEvaluation
public import ToClean.Circuit.CountedReceipt

/-! # Counted gap publications on the original source Memory rows

A source register or RAM row publishes its own two rank words, gated by its existing
activity bit. Its count uses the same predecessor-keyed private index as its original
input. The terminal publishes its predecessor and the fixed four-limb endpoint.
-/

public section

open Clean

namespace SP1Clean.Soundness.OrderedMemoryGapProviders

open Circuit Air.Flat Semantics SnapshotMemoryEnsemble

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

local notation "F" => ZMod p
/-- Adjacent values in the memory walk, in previous-to-current order. -/
abbrev Edge := ProvablePair Word Word

private def packed {p : ℕ} (w : Var Word (ZMod p)) : Clean.U64Expr (ZMod p) :=
  w[0].val + w[1].val * 65536 + w[2].val * 4294967296 + w[3].val * 281474976710656

private def decoded {p : ℕ} (w : Word (ZMod p)) : UInt64 :=
  UInt64.ofNat w[0].val + UInt64.ofNat w[1].val * (65536 : UInt64) +
    UInt64.ofNat w[2].val * (4294967296 : UInt64) + UInt64.ofNat w[3].val * (281474976710656 : UInt64)

omit [Fact (2 ^ 17 < p)] in
private theorem packed_eval (w : Var Word F) (env : ProverEnvironment F) :
    (packed w).eval ⟨env,#[],0⟩ = decoded (Eval.eval env.toEnvironment w) := by
  simp [packed, decoded, circuit_norm]

private def countsName (name : String) : String := name ++ ".gap_counts"

private def orderedCount {Payload : TypeMap} [ProvableType Payload] (name : String) :
    CountedReceipt.CountHint F (OrderedMemoryProvider.RowInput Payload) where
  expression row := .hintGet (countsName name) 1 (Witgen.HintIndex.row name (packed row.1.link.previous)) 0
  value row hint := ((hint (countsName name) 1)[(Witgen.HintIndex.lookupRow name hint
    (decoded row.1.link.previous)).toNat]?.getD default)[0]
  eval_eq := by
    rintro ⟨⟨payload, previous, current, comparison⟩, active⟩ env
    simp only [Witgen.FExprOver.eval, Witgen.HintIndex.eval_row, packed_eval, circuit_norm]

private def terminalCount : CountedReceipt.CountHint F OrderedBoundary.TerminalInputs where
  expression _ := .hintGet (countsName s!"sp1.native.{channelName}.terminal") 1 0 0
  value _ hint := ((hint (countsName s!"sp1.native.{channelName}.terminal") 1)[0]?.getD default)[0]
  eval_eq _ _ := rfl

private def providerProjection {Payload : TypeMap} :
    Receipt.Projection F (OrderedMemoryProvider.RowInput Payload) Edge where
  gate row _ := row.2
  message row _ := (row.1.link.previous, row.1.link.current)

private def terminalProjection : Receipt.Projection F OrderedBoundary.TerminalInputs Edge where
  gate _ _ := 1
  message row _ := (row.previous, const OrderedMemoryEnsemble.endKey)

/-- The private count column attached to this table. -/
def countFor (s : MemorySnapshot) (id : TableId) :
    CountedReceipt.CountHint F (viewFor (p := p) s id).component.Input :=
  match id with
  | .registers => orderedCount s!"{(SnapshotRegisterProvider.circuit (p := p) s).name}.{channelName}"
  | .ram => orderedCount s!"{(SnapshotRamProvider.circuit (p := p) s).name}.{channelName}"
  | .terminal => terminalCount

/-- Extract the adjacent timestamps from the registered ordered row. -/
def projectionFor (s : MemorySnapshot) (id : TableId) :
    Receipt.Projection F (viewFor (p := p) s id).component.Input Edge :=
  match id with
  | .registers => providerProjection
  | .ram => providerProjection
  | .terminal => terminalProjection

/-- The original ordered Memory component with its counted gap publication. -/
@[expose] def component (s : MemorySnapshot) (id : TableId) : Component F :=
  let old := (viewFor (p := p) s id).component
  { circuit := CountedReceipt.circuit old.circuit OrderedMemoryGap.channel (fun _ _ => trivial)
      (countFor s id) (projectionFor s id)
    generation := old.generation
    Assumptions := old.Assumptions
    circuit_assumptions_of_assumptions := old.circuit_assumptions_of_assumptions }

/-- All original constraints still run against the same symbolic cells. -/
theorem constraints (s : MemorySnapshot) (id : TableId) :
    (component (p := p) s id).operations.constraints = (viewFor s id).component.operations.constraints :=
  CountedReceipt.constraints _ _ (fun _ _ => trivial) _ _

/-- Every lookup against fixed or derived data keeps its original input. -/
theorem lookups (s : MemorySnapshot) (id : TableId) :
    (component (p := p) s id).operations.lookups = (viewFor s id).component.operations.lookups :=
  CountedReceipt.lookups _ _ (fun _ _ => trivial) _ _

/-- Every original channel, including Memory and its private cursor, has exactly its
previous symbolic ledger on the widened row. -/
theorem interactions (s : MemorySnapshot) (id : TableId) (selected : RawChannel F)
    (different : selected ≠ OrderedMemoryGap.channel.toRaw) :
    (component s id).operations.interactionsWith selected =
      (viewFor s id).component.operations.interactionsWith selected :=
  CountedReceipt.interactions _ _ (fun _ _ => trivial) _ _ _ different

private theorem silent (s : MemorySnapshot) (id : TableId) :
    OrderedMemoryGap.channel.toRaw ∉ (viewFor (p := p) s id).component.circuit.channels := by
  intro mem
  have names := List.mem_map_of_mem (f := RawChannel.name) (view_channels_subset s id mem)
  simp [MemorySnapshot.registerTable, StaticTable.ofRows, StaticTable.channel, OrderedMemoryGap.channel,
    Channels.byteChannel,Channels.memoryChannel,OrderedBoundary.channel,channelName,
    InitialMemoryLookup.membership, Channel.toRaw] at names

omit [Fact (2 ^ 17 < p)] in
private theorem eval_provider {Payload : TypeMap} [ProvableType Payload] (env : Environment F)
    (row : Var (OrderedMemoryProvider.RowInput Payload) F) :
    Eval.eval env ((providerProjection (p := p)).message row 0) =
      ((Eval.eval env row).1.link.previous, (Eval.eval env row).1.link.current) := by
  rcases row with ⟨⟨payload, previous, current, comparison⟩, active⟩
  simp only [providerProjection,circuit_norm]

omit [Fact (2 ^ 17 < p)] in
private theorem eval_terminal (env : Environment F) (row : Var OrderedBoundary.TerminalInputs F) :
    Eval.eval env ((terminalProjection (p := p)).message row 0) =
      ((Eval.eval env row).previous, OrderedMemoryEnsemble.endKey) := by
  rcases row with ⟨previous, comparison⟩
  simp only [terminalProjection,circuit_norm,Vector.map_id']

private theorem eval_edge (s : MemorySnapshot) (id : TableId) (env : Environment F) :
    Eval.eval env ((projectionFor (p := p) s id).message (viewFor (p := p) s id).component.rowInputVar
      (viewFor (p := p) s id).component.rowOffset) = (viewFor s id).edge env := by
  have provider (Payload : TypeMap) [ProvableType Payload] :=
    eval_provider env (varFromOffset (OrderedMemoryProvider.RowInput Payload) 0)
  simp only [eval_varFromOffset_valueFromOffset] at provider
  have terminal := eval_terminal env (varFromOffset OrderedBoundary.TerminalInputs 0)
  rw [eval_varFromOffset_valueFromOffset] at terminal
  cases id with
  | registers => exact provider SnapshotRegisterProvider.Inputs
  | ram => exact provider Word
  | terminal => exact terminal

/-- The entire physical gap ledger has one occurrence. Its weight is the physical activity
times the last cell and its endpoints are those from the original ordered transition. -/
theorem row_gap (s : MemorySnapshot) (id : TableId) (env : Environment F) :
    let view := viewFor (p := p) s id
    (component s id).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env =
      [OrderedMemoryGap.channel.pushedIfValue (env view.activity * env.get view.component.width) (view.edge env)] := by
  intro view
  rw [show (component s id).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env = _ from
    CountedReceipt.row_receipt _ _ (fun _ _ => trivial) _ _ (silent s id) env]
  rw [← eval_edge s id env]
  cases id <;> rfl

/-- Adding a counted push preserves the original local constraint and guarantee checks
on the very same wider row environment. -/
theorem row_valid (s : MemorySnapshot) (id : TableId) (env : Environment F)
    (checked : (viewFor s id).component.operations.ConstraintsHold env)
    (guarantees : (viewFor s id).component.operations.FullGuarantees env) :
    (component s id).operations.ConstraintsHold env ∧ (component s id).operations.FullGuarantees env := by
  refine ⟨by simpa only [Operations.ConstraintsHold,constraints,lookups] using checked,?_⟩
  intro i member pull
  have selected : i ∈ (component s id).operations.interactionsWith i.channel :=
    List.mem_filter.mpr ⟨member,by simp⟩
  by_cases same : i.channel = OrderedMemoryGap.channel.toRaw
  · rw [same] at selected
    have mapped := List.mem_map_of_mem (f := AbstractInteraction.eval env) selected
    change i.eval env ∈ (component s id).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env at mapped
    rw [row_gap] at mapped
    have dir := congrArg Interaction.direction (List.mem_singleton.mp mapped)
    change i.direction = .push at dir
    cases pull.symm.trans dir
  · rw [interactions s id i.channel same] at selected
    exact guarantees i (List.mem_filter.mp selected).1 pull

end SP1Clean.Soundness.OrderedMemoryGapProviders
