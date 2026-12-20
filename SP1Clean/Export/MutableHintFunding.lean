module

public import SP1Clean.Proofs.Completeness.MutableHintTables
public import SP1Clean.Export.WriteEndpointJoins
public import SP1Clean.Export.CheckedLedger
import ToClean.Air.GuardedLedger

/-! # Exact physical funding of the mutable HINT queue

The chronological state chain funds all three guarded HINT families and every allocating
WRITE. The verifier endpoints and the seal rebase are separate signed occurrences.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat WitnessGeneration Semantics HintQueue Machine Soundness TraceGen FormalModel.Shard
open HostHintQueue WriteAllocation WriteEffects.Witness MutableHintQueue

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events) (data : ProverData SP1Field)

/-- Four endpoint occurrences and two signed sites at every physical row of all four demand tables. -/
@[expose] noncomputable def mutableQueueSites (entries : List Entry) : Nat :=
  2 * ((HintHandlers.readTable run data).length + (HintHandlers.lengthTable run false data).length +
    (HintHandlers.lengthTable run true data).length + demandHeight (inputs entries).openings.length) + 4

private theorem pair_size {I : Type} (rows : List I) [Zero I] (edge : I → State SP1Field × State SP1Field) :
    ((guardedRows rows).flatMap (pair edge)).length = 2 * demandHeight rows.length := by
  simp [List.length_flatMap,pair,List.map_const',guardedRows_length,Nat.mul_comm]

private theorem pair_sum {I : Type} [Zero I] (rows : List I) (edge : I → State SP1Field × State SP1Field) (msg : Array SP1Field) :
    balanceOf ((guardedRows rows).flatMap (pair edge)) msg =
      balanceOf ((rows.map edge).flatMap (fun e => [stateChannel.pulledValue e.1,stateChannel.pushedValue e.2])) msg := by
  rw [guardedRows_balanceOf]
  · rw [List.flatMap_map]
    rfl
  · unfold pair
    rw [balanceOf_cons,balanceOf_cons]
    simp [Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult,show balanceOf ([] : List (Interaction SP1Field)) msg = 0 from rfl]
    exact ite_self 0

private theorem units {initial actual : State SP1Field} {g : List (State SP1Field × State SP1Field)}
    (linked : (initial :: g.map Prod.snd).Perm (actual :: g.map Prod.fst)) :
    LogUpBalanced (stateChannel.transitionLedger initial actual g id) := by
  have matched := (stateChannel.transitionLedger_balanced_iff initial actual g id).mpr linked
  apply matched.logUp_of_isBool
  intro i member
  simp only [Channel.transitionLedger,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at member
  rcases member with (rfl | rfl) | ⟨r,_,rfl | rfl⟩ <;> exact Or.inr rfl

/-- All six state participants fund their complete ledger on the generated physical tables.
Disabled sites and the public rebase are included in the physical fit bound. -/
theorem mutableQueue_funded (readers : Readers) {entries : List Entry}
    (compiled : native? ctx.image ctx.source events readers = some entries) (openFit) :
    let ch := (stateChannel (p := SP1Prime)).toRaw
    let initial : State SP1Field := HostHintQueueBoundary.initial ctx.source.host.io.hints
    let final : State SP1Field := ctx.rebasedHintQueue
    let sealed := HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints (outgoingState (ctx := ctx) run) data
    let handlers := (HintHandlers.readTable run data).interactionsWith ch ++
      ((HintHandlers.lengthTable run false data).interactionsWith ch ++ (HintHandlers.lengthTable run true data).interactionsWith ch)
    let ledger := (handlers ++ [stateChannel.pushedValue initial,stateChannel.pulledValue final]) ++
      (sealed.interactionsWith ch ++ (openTable (inputs entries).openings data openFit).interactionsWith ch)
    CheckedLedger ledger (mutableQueueSites (ctx := ctx) run data entries) := by
  intro ch initial final sealed handlers ledger
  let hs := HintHandlers.history ctx.image ctx.source events
  let rd := HintHandlers.readRows hs
  let ln := fun empty => HintHandlers.lengthRows empty hs
  let os := (inputs entries).openings
  let er (r : HostHintReadChip.Inputs SP1Field) := (r.previous,r.next)
  let el (r : HostHintLengthChip.Inputs SP1Field) := (r.previous,r.next)
  let eo (r : Open SP1Field) := (r.previous,r.outgoing)
  let physical := rd.map er ++ (ln false).map el ++ (ln true).map el ++ os.map eo
  let actual := outgoingState (ctx := ctx) run
  have trace := ordered run readers (HintQueueReaders.finalCursor_done run)
  let es := events.zipIdx.flatMap (atCut ctx.image ctx.source events readers)
  have chain : initial :: es.map Prod.snd = es.map Prod.fst ++ [actual] := by
    simpa only [initial,es,actual,outgoingState,HostHintQueueBoundary.initial,stateAt,List.take_zero,List.foldl_nil,
      ofList_size,List.take_length] using trace
  have generated : physical.Perm es := generated_edges run readers compiled
  have order : (initial :: es.map Prod.snd).Perm (actual :: es.map Prod.fst) := by
    rw [chain]
    exact List.perm_append_comm
  have link : (initial :: physical.map Prod.snd).Perm (actual :: physical.map Prod.fst) :=
    ((generated.map _).cons initial).trans (order.trans ((generated.symm.map _).cons actual))
  let signed (e : State SP1Field × State SP1Field) := [stateChannel.pulledValue e.1,stateChannel.pushedValue e.2]
  have paid := stateChannel.logUp_append_terminal initial actual final (physical.flatMap signed) (units link)
  have opened := opening_ledger data (inputs entries).openings openFit
  have sealedLedger : sealed.interactionsWith ch = [stateChannel.pulledValue actual,stateChannel.pushedValue final] := by
    rw [Table.interactionsWith_eq_filter]
    change ((HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints actual data).interactions.filter _) = _
    rw [HostHintSnapshot.Seal.tableFor_ledger]
    simp [ch,final,HostHintSnapshot.channel,stateChannel,Channel.toRaw,Channel.pulledValue,Channel.pushedValue]
  have rows : ledger =
      ((((guardedRows rd).flatMap (pair er) ++ ((guardedRows (ln false)).flatMap (pair el) ++ (guardedRows (ln true)).flatMap (pair el))) ++
        [stateChannel.pushedValue initial,stateChannel.pulledValue final]) ++
       ([stateChannel.pulledValue actual,stateChannel.pushedValue final] ++ (guardedRows os).flatMap (pair eo))) := by
    simp only [ledger,handlers,read_ledger run data,length_ledger run data,opened,sealedLedger,ch]
    rfl
  have height := HintHandlers.tables_heights run data
  have count : ledger.length = mutableQueueSites (ctx := ctx) run data entries := by
    rw [rows]
    simp only [List.length_append,List.length_cons,List.length_nil,pair_size,mutableQueueSites,
      height.1,(height.2.2.1 false).1,(height.2.2.1 true).1,rd,ln,hs,os]
    omega
  obtain ⟨entries',built,_,_,_,_,opens,_⟩ := native_inputs run readers
  cases Option.some.inj (compiled.symm.trans built)
  have budget := run.2.2.1 .events
  rw [run.1.2.resources_events] at budget
  have small : demandHeight (inputs entries).openings.length ≤ 2^21 :=
    demandHeight_le_pow (opens ▸ (List.countP_le_length ..).trans budget)
  apply CheckedLedger.of_size_lt count
  · unfold mutableQueueSites
    have r := height.2.1
    have a := (height.2.2.1 false).2
    have b := (height.2.2.1 true).2
    change _ < SP1Prime
    unfold SP1Prime
    omega
  · intro msg
    have net := paid msg
    change balanceOf (([stateChannel.pushedValue initial,stateChannel.pulledValue final] ++ physical.flatMap signed) ++
      [stateChannel.pulledValue actual,stateChannel.pushedValue final]) msg = 0 at net
    rw [rows]
    simp only [physical,List.flatMap_append,balanceOf_append] at net
    simp only [balanceOf_append,pair_sum]
    change _ = 0
    rw [← net]
    ac_rfl

end SP1Clean.Export.WriteObservationAssembly
