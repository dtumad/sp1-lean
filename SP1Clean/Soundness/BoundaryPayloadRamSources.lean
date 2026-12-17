module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.BoundaryPayloadRam
public import SP1Clean.Soundness.WriteHostSources
public import SP1Clean.Soundness.WriteOrdinarySources
public import ToClean.Air.EnsembleRelabel

/-! # Publishing both sides of the original RAM transfer

The nine ordinary Memory families publish their first pull/push pair with the
CPU row's incoming clock. Both HINT_READ word variants expose exactly the same
message directly. The original constraints, row widths and generation modes are
retained at every publisher.
-/

public section

namespace SP1Clean.BoundaryPayload.RamSources
open Circuit Air.Flat Channels Soundness WriteProbe

/-- The nine ordinary families with an actual RAM port, including loads into x0. -/
@[expose] def instructions : List InstructionChipId :=
  [.loadByte,.loadHalf,.loadWord,.loadDouble,.loadX0,.storeByte,.storeHalf,.storeWord,.storeDouble]

/-- Both physical HINT_READ word components issue a real RAM transfer. -/
inductive Family where
  | ordinary (id : InstructionChipId) (ram : id ∈ instructions)
  | hint (last : Bool)

/-- The existing read-back decorators already present in the supervisor. -/
@[expose] def original : Family → Component SP1Field
  | .ordinary id _ => OrdinarySources.component id
  | .hint last => HostSources.component (.word last)

/-- Use the input encoding of the instruction selected by the physical inventory. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Inputs :=
  (supportedChipFor (p := SP1Prime) id).kind.provableInputs

/-- The released port first pulls its displaced word and then pushes its new word. -/
private theorem length (id : InstructionChipId)
    (r : Var (supportedChipFor (p := SP1Prime) id).kind.Inputs SP1Field) (n : ℕ) :
    2 ≤ ((OrdinarySources.layout id).memory r n).length := by
  cases id <;> exact of_decide_eq_true rfl

private def ordinary (id : InstructionChipId) (ram : id ∈ instructions) :
    Receipt.Projection SP1Field (original (.ordinary id ram)).Input HostRamAccessChip.Message where
  gate r n :=
    let bus := (OrdinarySources.layout id).memory r n
    (bus[0]'(by dsimp only [bus]; have := length id r n; omega)).mult
  message r n :=
    let bus := (OrdinarySources.layout id).memory r n
    let clock := (OrdinarySources.layout id).incoming r
    let prior := (bus[0]'(by dsimp only [bus]; have := length id r n; omega)).msg
    let posted := (bus[1]'(by dsimp only [bus]; have := length id r n; omega)).msg
    ⟨clock.clk_high,clock.clk_low,prior.addr0,prior.addr1,prior.addr2,prior.value,posted.value⟩

/-- One projected receipt for the sole RAM port at this component. -/
def projection : (f : Family) → Receipt.Projection SP1Field (original f).Input HostRamAccessChip.Message
  | .ordinary id ram => ordinary id ram
  | .hint _ => ⟨fun r _ => r.2,fun r _ => r.1.ram.message⟩

/-- Each source adds one signed occurrence with its actual activity bit. -/
@[expose] def component (f : Family) : Component SP1Field where
  circuit := Receipt.circuit (original f).circuit ramChannel (fun _ _ => trivial) (projection f)
  generation := (original f).generation
  Assumptions := (original f).Assumptions
  circuit_assumptions_of_assumptions := (original f).circuit_assumptions_of_assumptions

/-- Original validity and every preceding channel are preserved on the same physical arrays. -/
theorem sameRows (f : Family) : Component.SameRows (fun ch => ch ≠ ramChannel.toRaw)
    (component f) (original f) where
  name := rfl
  width := rfl
  fixed := by
    funext rows
    cases mode : (original f).generation <;> simp only [component,Component.FixedRowsMatch,mode]
    rfl
  constraints := Receipt.constraints _ _ (fun _ _ => trivial) _
  lookups := Receipt.lookups _ _ (fun _ _ => trivial) _
  interactions := Receipt.interactions _ _ (fun _ _ => trivial) _

/-- The first two physical emissions in every ordinary RAM family have opposite
directions, identical authentic multiplicity, and exactly the same aligned key. -/
theorem ordinary_pair (id : InstructionChipId) (ram : id ∈ instructions)
    (r : Var (supportedChipFor (p := SP1Prime) id).kind.Inputs SP1Field) (n : ℕ) :
    let bus := (OrdinarySources.layout id).memory r n
    let old := bus[0]'(by dsimp only [bus]; have := length id r n; omega)
    let new := bus[1]'(by dsimp only [bus]; have := length id r n; omega)
    old.direction = .pull ∧ new.direction = .push ∧ old.mult = new.mult ∧
      old.msg.addr0 = new.msg.addr0 ∧ old.msg.addr1 = new.msg.addr1 ∧ old.msg.addr2 = new.msg.addr2 := by
  cases id <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | simp [instructions] at ram

end SP1Clean.BoundaryPayload.RamSources
