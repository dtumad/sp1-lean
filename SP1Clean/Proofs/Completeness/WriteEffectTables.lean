import ToClean.Air.GuardedOutput
import SP1Clean.Proofs.Operations.WritePlacementPlans
import SP1Clean.Proofs.Operations.WriteRequestRows
import SP1Clean.Proofs.Operations.WriteOctetRows
import SP1Clean.Proofs.Completeness.WriteBlockLedgers
import SP1Clean.Proofs.Completeness.WriteBufferTables
import SP1Clean.Proofs.Completeness.WriteDispatchTable

/-! # Constructing the native WRITE effect tables

Every span supplies its entire header for classification, and every aligned word supplies its original address, clock and value.
The dispatcher takes each classified request at that same clock. The ledgers retain every physical padding occurrence.
-/

namespace SP1Clean.WriteEffects
open Air.Flat Circuit
open scoped Classical
private abbrev F := ZMod SP1Prime

/-- One guarded classifier row for every full WRITE header. -/
def requestTable (rows : List (Request F)) (data : ProverData F) (fit : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) : Table F :=
  Table.ofInputs requestComponent (WitnessGeneration.guardedRows rows) data ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)

/-- Decode every physical aligned word before trimming or dispatching its bytes. -/
def octetTable (rows : List (WordRow F)) (data : ProverData F) (fit : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) : Table F :=
  Table.ofInputs wordComponent (WitnessGeneration.guardedRows rows) data ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)

/-- Classifiers pull exactly their full incoming headers. -/
theorem requestTable_headers (rows : List (Request F)) (data : ProverData F) (fit) :
    (requestTable rows data fit).interactionsWith WriteBuffer.effectHeaderChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => WriteBuffer.effectHeaderChannel.pulledIfValue r.2 r.1.header) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger requestComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact request_header_at

/-- Each classified request is emitted once at its physical activity. -/
theorem requestTable_requests (rows : List (Request F)) (data : ProverData F) (fit) :
    (requestTable rows data fit).interactionsWith requestChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => requestChannel.pushedIfValue r.2 r.1) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger requestComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact request_output_at

/-- Decoders pull the exact incoming clock, aligned address and data word. -/
theorem octetTable_words (rows : List (WordRow F)) (data : ProverData F) (fit) :
    (octetTable rows data fit).interactionsWith WriteBuffer.wordChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => WriteBuffer.wordChannel.pulledIfValue r.2 r.1.read) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger wordComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact decoder_word_at

/-- The chronological dispatcher receives the complete request, including its classified route. -/
theorem dispatchTable_requests (rows : List (Dispatch F)) (data : ProverData F) (fit) :
    (dispatchTable rows data fit).interactionsWith requestChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => requestChannel.pulledIfValue r.2 r.1.request) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger dispatchComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact dispatch_request_at

/-- The generated decoder publishes all eight canonical lanes at every physical position.
The all-zero padding input also satisfies the underlying decoder's range assumption. -/
theorem octetTable_octets (rows : List (WordRow F)) (data : ProverData F) (fit)
    (bounded : ∀ r ∈ rows, r.read.value.isU64) :
    (octetTable rows data fit).interactionsWith octetsChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => octetsChannel.pushedIfValue r.2 r.1.octets) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_built_ledger wordComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  intro requested used
  let c := wordComponent (p := SP1Prime)
  let committed := c.inputData (WitnessGeneration.guardedRows rows) data
  let env := ProverEnvironment.fromArray (c.buildRow requested committed (.empty _)) committed (.empty _)
  let I := ProvablePair WordRow field
  let iv := varFromOffset I (F := F) 0
  have inputValue : valueFromOffset I 0 env.toEnvironment = requested :=
    c.rowInput_buildRow requested committed committed (.empty _)
  have read : eval env.toEnvironment iv.1 = requested.1 := by
    have first : eval env.toEnvironment iv.1 = (eval env.toEnvironment iv).1 := by simp only [I,circuit_norm]
    rw [first,show iv = varFromOffset I 0 from rfl,eval_varFromOffset_valueFromOffset,inputValue]
  have range : requested.1.read.value.isU64 := by
    rcases List.mem_append.mp used with active | padding
    · obtain ⟨r,m,rfl⟩ := List.mem_map.mp active
      exact bounded r m
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp padding
      intro i
      change ((fromElements (M := WordRow) (Vector.replicate _ (0 : F))).read.value[i]).val < 2^16
      simp [fromElements,circuit_norm]
      have zero : ((Vector.replicate 7 (0 : F)).extract 3 7)[i.val] = 0 := by
        rw [Vector.getElem_extract,Vector.getElem_replicate]
      exact (congrArg ZMod.val zero).trans_lt (by decide)
  have spec := Guarded.generated_child_spec wordCircuit wordGuardSupported iv (size I) env
    (c.buildRow_usesLocalWitnesses requested committed (.empty _)) (by
      rw [read]
      exact range) trivial
  rw [read] at spec
  have output : c.rowOutput env.toEnvironment = WordOctets.decode requested.1.read.value := spec.2
  change c.operations.interactionValuesWith octetsChannel.toRaw env.toEnvironment = _
  rw [decoder_octets_at]
  dsimp only [I] at inputValue
  simp only [physicalOctets,inputValue,output,c,WordRow.octets]

/-- Even an ignored placement consumes its original full octet occurrence. -/
theorem groupTable_octets (rows : List (Group F)) (data : ProverData F) (fit) :
    (groupTable rows data fit).interactionsWith octetsChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => octetsChannel.pulledIfValue r.2 r.1.octets) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger groupComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact group_octets_at

/-- Every guest group consumes its own alignment plan, including ignored or empty windows. -/
theorem groupTable_plans (rows : List (Group F)) (data : ProverData F) (fit) :
    (groupTable rows data fit).interactionsWith sliceChannel.toRaw =
      (WitnessGeneration.guardedRows rows).map (fun r => sliceChannel.pulledIfValue r.2 r.1.plan) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger groupComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact group_plan_at

end SP1Clean.WriteEffects
