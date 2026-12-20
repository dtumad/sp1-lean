module

public import SP1Clean.Export.SpatialReadLedgerRegistry
public import SP1Clean.Export.SpatialReadBlock
import ToClean.Air.AppendedAuthentication

/-! # Complete private packet ledgers of the event-counted spatial shard

The public verifier, the original supervisor and the retained host suffix contribute
no occurrences on these four channels. The marked ROM and its scalar counter preserve
each complete ledger. All seven packet roles are evaluated at their canonical positions.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe

private noncomputable def select (ch : RawChannel SP1Field) (c : Component SP1Field) : Bool := (c.circuit.channels.map RawChannel.name).contains ch.name

private def chosen {α : Type*} (xs : List α) (bits : List Bool) := (xs.zip bits).filterMap (fun (x,b) => if b then some x else none)

private theorem only_registered (ch : RawChannel SP1Field) (rows : List (Table SP1Field)) :
    rows.flatMap (·.interactionsWith ch) =
      (chosen rows ((rows.map Table.component).map (select ch))).flatMap (·.interactionsWith ch) := by
  induction rows with
  | nil => rfl
  | cons t rest ih =>
    cases pick : select ch t.component
    · have off : ch ∉ t.component.circuit.channels := by
        intro used
        have yes : select ch t.component = true := List.contains_iff_mem.mpr (List.mem_map_of_mem used)
        exact Bool.noConfusion (pick.symm.trans yes)
      simpa only [chosen,List.map_cons,List.zip_cons_cons,List.filterMap_cons,pick,Bool.false_eq_true,↓reduceIte,
        List.flatMap_cons,t.interactionsWith_nil_of_channel_not_mem off,List.nil_append] using ih
    · simp only [chosen,List.map_cons,List.zip_cons_cons,List.filterMap_cons,pick,↓reduceIte,List.flatMap_cons]
      exact congrArg (t.interactionsWith ch ++ ·) ih

private def sites : Protocol → List Bool
  | .headers => [false,false,true,true,false,false,false]
  | .buffer => [false,false,false,true,true,false,false]
  | .reads => [false,true,true,false,true,false,false]
  | .versions => [true,true,false,false,false,true,false]

private theorem protocol_slots (ctx : InstalledAssembly.Context) (ch : RawChannel SP1Field) :
    (packetComponents ++ extra ctx).map (select ch) = packetComponents.map (select ch) ++
      [["sp1.native.write_source_words",(OrderedMemoryGap.channel (p := SP1Prime)).name,(versionChannel (p := SP1Prime)).name],
        ["sp1.native.write_source_words"]].map (fun ns => ns.contains ch.name) := by
  let names := (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).channel.toRaw.name
  have same : names = "sp1.native.write_source_words" := by
    change (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name = _
    simp only [QuietOpening.source,ByteMemory.wordTable,StaticTable.ofRows]
  change packetComponents.map (select ch) ++ [[names,(OrderedMemoryGap.channel (p := SP1Prime)).name,(versionChannel (p := SP1Prime)).name],
    [names]].map (fun (ns : List String) => ns.contains ch.name) = _
  rw [same]

private theorem sites_eq (ctx : InstalledAssembly.Context) (k : Protocol) :
    (packetComponents ++ extra ctx).map (select k.channel) = sites k := by
  rw [protocol_slots]
  cases k <;> rfl

/-- The counted temporal supplier is the sole added readback owner. -/
theorem readback_role (b : Block) {ctx : InstalledAssembly.Context} (roles : b.previous.map Table.component = packetComponents)
    (added : b.added.map Table.component = extra ctx) :
    ((b.previous ++ b.added).flatMap (·.interactionsWith readbackChannel.toRaw)) = b.point.interactionsWith readbackChannel.toRaw := by
  rw [only_registered,List.map_append,roles,added,protocol_slots]
  change (chosen (b.previous ++ b.added) [true,false,false,false,false,false,false]).flatMap _ = _
  simp [chosen,Block.previous,Block.added]

/-- The four complete private packet ledgers use the original issued receipt ordering. -/
@[expose] noncomputable def Block.ledger (b : Block) : Protocol → List (Interaction SP1Field)
  | .headers => b.packet.interactionsWith WritePacket.channel.toRaw ++ b.spans.interactionsWith WritePacket.channel.toRaw
  | .buffer => b.spans.interactionsWith WriteBuffer.channel.toRaw ++ b.words.interactionsWith WriteBuffer.channel.toRaw
  | .reads => b.probe.interactionsWith readChannel.toRaw ++ b.packet.interactionsWith readChannel.toRaw ++ b.words.interactionsWith readChannel.toRaw
  | .versions => b.point.interactionsWith versionChannel.toRaw ++ b.opening.interactionsWith versionChannel.toRaw ++ b.probe.interactionsWith versionChannel.toRaw

/-- Natural occurrence count for each complete channel, including zero-weight padding. -/
@[expose] def Block.siteCount (b : Block) : Protocol → ℕ
  | .headers => b.packet.length + b.spans.length
  | .buffer => 2 * (b.spans.length + b.words.length)
  | .reads => b.probe.length + b.packet.length + b.words.length
  | .versions => b.point.length + b.opening.length + b.probe.length

private theorem roles_paid (b : Block) {ctx : InstalledAssembly.Context} (roles : b.previous.map Table.component = packetComponents)
    (added : b.added.map Table.component = extra ctx) (k : Protocol) :
    ((b.previous ++ b.added).flatMap (·.interactionsWith k.channel)).Perm (b.ledger k) := by
  rw [only_registered,List.map_append,roles,added,sites_eq]
  cases k <;> simp [chosen,Block.previous,Block.added,sites,Block.ledger,Protocol.channel,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

variable {ctx : InstalledAssembly.Context} (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block)
    {original : WriteProbe.AccessInventory.Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg)

/-- Each of these four channels is paid on the complete 121-table public witness itself. -/
theorem whole_packet_ledgers :
    let spatial := install ctx w b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    ∀ k : Protocol, CheckedLedger (full.interactionsWith k.channel) (b.siteCount k) := by
  intro spatial full k
  have fromBase := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events k.channel (registered ctx k)
  change full.interactionsWith k.channel = spatial.interactionsWith k.channel at fromBase
  have zero : w.verifierInteractionsWith k.channel = [] := verifier_silent ctx k _
  have silent := quiet_parts ctx k w
  have same := install_ledger ctx w b.previous b.added cert.previous_roles cert.added_roles k.channel
  change spatial.interactionsWith k.channel = _ at same
  rw [zero,silent.1,silent.2,List.nil_append,List.nil_append,List.append_nil,← List.flatMap_append] at same
  have perm := (List.Perm.of_eq (fromBase.trans same)).trans (roles_paid b cert.previous_roles cert.added_roles k)
  apply CheckedLedger.of_perm _ perm
  cases k
  · exact cert.headers
  · exact cert.buffer
  · exact cert.reads
  · exact cert.versions

/-- The aligned-word snapshot has exactly two owners in the entire physical registry.
Its fixed membership and opening rows match including padding, at their combined height. -/
theorem whole_word_ledger :
    let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
    let ch := src.channel.toRaw
    let spatial := install ctx w b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (full.interactionsWith ch) (src.height + b.opening.length) := by
  intro src ch spatial full
  have absent : ch ∉ (OrderedGaps.assembly ctx).channels := word_channel_absent ctx
  have noOld := w.interactionsWith_nil_of_not_registered ch absent
  change w.verifierInteractionsWith ch ++ w.tables.flatMap (·.interactionsWith ch) = [] at noOld
  obtain ⟨verifier,tables⟩ := List.append_eq_nil_iff.mp noOld
  have quiet (xs : List (Table SP1Field)) (included : xs ⊆ w.tables) : xs.flatMap (·.interactionsWith ch) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ used => List.flatMap_eq_nil_iff.mp tables _ (included used))
  have before := quiet (w.tables.take (packetWindow ctx).start) (fun _ mod => List.mem_of_mem_take mod)
  have after := quiet (w.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count))
    (fun _ mod => List.mem_of_mem_drop mod)
  have previous : b.previous.flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t member
    apply t.interactionsWith_nil_of_channel_not_mem
    exact fun used => absent ((OrderedGaps.assembly ctx).tables_channels _ (packet_registered ctx
      (cert.previous_roles ▸ List.mem_map_of_mem member)) used)
  have prior := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events ch List.mem_cons_self
  change full.interactionsWith ch = spatial.interactionsWith ch at prior
  rw [prior,install_ledger,verifier,before,after,previous,List.nil_append,List.nil_append,List.nil_append,List.nil_append]
  change CheckedLedger (b.opening.interactionsWith ch ++ (b.fixed.interactionsWith ch ++ [])) _
  rw [List.append_nil]
  exact cert.fixedWords.of_perm List.perm_append_comm

end SP1Clean.Export.NativeShard.SpatialReads
