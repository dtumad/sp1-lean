module

public import SP1Clean.Export.PrivateHintSource
public import SP1Clean.Native.Operations.PrivateHintBudget
public import SP1Clean.Native.Operations.PrivateHintPrefix
public import SP1Clean.Native.Operations.HintQueueSource

/-! # Three hint-provider channels on one private FIFO

One fixed allocation carries the queue, its suffix sums and the signed publications at the
node, word and suffix channels. The source data is shared by all three checks.
-/

public section

open Clean hiding Table

namespace SP1Clean.HostHintQueue.PrivateSource.Providers
open Circuit Air.Flat Semantics Semantics.HintQueue

/-- Public FIFO limits and the number of occurrences reserved on each native channel. -/
structure Capacity where
  /-- Maximum number of source buffers. -/
  nodes : Nat
  /-- Maximum length of an individual buffer. -/
  bytes : Nat
  /-- Number of immutable node publications. -/
  nodePorts : Nat
  /-- Number of immutable word publications. -/
  wordPorts : Nat
  /-- Number of suffix occupancy publications, including any uses of pointer zero. -/
  suffixPorts : Nat
deriving Repr, DecidableEq

/-- A single copy of the private queue feeds all three physical provider channels. -/
structure Opening (c : Capacity) (F : Type) where
  /-- The packed FIFO and its inclusive byte totals. -/
  fifo : Suffix.State c.nodes c.bytes F
  /-- Original pointer, predecessor and buffer length with its signed weight. -/
  nodes : StaticTable.Ports NodeRecord c.nodePorts F
  /-- Padded eight-byte words with their native weights. -/
  words : StaticTable.Ports WordRecord c.wordPorts F
  /-- Original root, count and byte total with its native weight. -/
  suffixes : StaticTable.Ports HintNodeOccupancy.Receipt c.suffixPorts F
deriving ProvableStruct

variable {c : Capacity}

/-- Project the previously supported word opening from the shared assignment. -/
@[expose] def Opening.wordSource {R : Type} (x : Opening c R) : SourcePorts c.nodes c.bytes c.wordPorts R :=
  (x.fifo.1,x.words)

/-- Authenticate all three batches, validating the queue and suffix sums once. -/
@[expose] def circuit (c : Capacity) : FormalAssertion SP1Field (Opening c) :=
  let suffixes := (Suffix.publications c.nodes c.bytes c.suffixPorts).contramap (J := Opening c)
    (fun x => (x.fifo,x.suffixes)) (fun x => (x.fifo,x.suffixes)) (fun env x => by cases x; simp only [circuit_norm])
  let nodes := ((nodeRows c.nodes c.bytes).publications c.nodePorts).contramap (J := Opening c)
    (fun x => (x.fifo.1,x.nodes)) (fun x => (x.fifo.1,x.nodes)) (fun env x => by cases x; simp only [circuit_norm])
  let words := (wordPublications c.nodes c.bytes c.wordPorts).contramap
    Opening.wordSource Opening.wordSource (fun env x => by cases x; simp only [Opening.wordSource,circuit_norm])
  suffixes.conjunction (nodes.conjunction words)

/-- Decide the same finite checks directly on the field assignment. -/
instance circuitDecidable (x : Opening c SP1Field) : Decidable ((circuit c).Spec x) := by
  letI := (Suffix.rows c.nodes c.bytes).decidePublications (x.fifo,x.suffixes)
  letI := (nodeRows c.nodes c.bytes).decidePublications (x.fifo.1,x.nodes)
  change Decidable ((((Suffix.scan _ _).Spec x.fifo) ∧ ((Suffix.rows _ _).publications _).Spec (x.fifo,x.suffixes)) ∧
    ((nodeRows _ _).publications _).Spec (x.fifo.1,x.nodes) ∧ (wordPublications _ _ _).Spec x.wordSource)
  infer_instance

/-- On a valid source inventory the three batches fund exactly the original native predicates. -/
theorem circuit_spec (x : Opening c SP1Field) (range : InRange (hints x.fifo.1)) :
    (circuit c).Spec x ↔ (Suffix.scan c.nodes c.bytes).Spec x.fifo ∧
      (sourceTable (hints x.fifo.1)).Funded x.nodes ∧
      (sourceWordInventory (hints x.fifo.1)).Funded x.words ∧
      (HintNodeOccupancy.sourceTable (hints x.fifo.1)).Funded x.suffixes := by
  have widths : HintNodeOccupancy.SourceEncodable (hints x.fifo.1) := by unfold InRange at range; exact ⟨by omega,by omega⟩
  change (Suffix.publications _ _ _).Spec (x.fifo,x.suffixes) ∧
    ((nodeRows _ _).publications _).Spec (x.fifo.1,x.nodes) ∧
    (wordPublications _ _ _).Spec x.wordSource ↔ _
  rw [Suffix.publications_iff _ _ widths,(nodeRows _ _).publications_spec,wordPublications_spec]
  constructor
  · rintro ⟨⟨scan,suffixes⟩,nodes,words⟩
    have valid := ((Suffix.scan_iff _ widths).mp scan).1
    exact ⟨scan,fun e mem paid => (containsNode_iff valid widths.1 _).mp ((nodeRows_contains ..).mp (nodes e mem paid)),
      fun e mem paid => (contains_inventory_iff valid range _).mp (words e mem paid),suffixes⟩
  · rintro ⟨scan,nodes,words,suffixes⟩
    have valid := ((Suffix.scan_iff _ widths).mp scan).1
    exact ⟨⟨scan,suffixes⟩,fun e mem paid => (nodeRows_contains ..).mpr ((containsNode_iff valid widths.1 _).mpr (nodes e mem paid)),
      fun e mem paid => (contains_inventory_iff valid range _).mpr (words e mem paid)⟩

/-- All input validity obligations are checked by the combined circuit. -/
theorem circuit_assumptions (x : Opening c SP1Field) : (circuit c).Assumptions x :=
  ⟨Suffix.publications_assumptions ..,(nodeRows _ _).publications_assumptions _,wordPublications_assumptions _⟩

/-- Native source inventories charge one unit per node and per byte in the 48-bit domain. -/
@[expose] def nativeBudget : Fin (2^48) := ⟨2^48-1,by decide⟩

/-- Bind the public FIFO prefix and the shared node/byte budget to the checked queue. -/
@[expose] def bootCircuit (c : Capacity) (ps : List Bytes) (limit : Fin (2^48) := nativeBudget) :
    FormalAssertion SP1Field (Opening c) :=
  let inputPrefix := (PublicPrefix.circuit c.nodes c.bytes ps).contramap (J := Opening c)
    (fun x => x.fifo.1) (fun x => x.fifo.1) (fun _ x => by cases x; simp only [circuit_norm])
  let budget := (Budget.circuit c.nodes c.bytes limit).contramap (J := Opening c)
    Opening.fifo Opening.fifo (fun _ x => by cases x; simp only [circuit_norm])
  (circuit c).andThen (inputPrefix.conjunction budget) fun x ok =>
    ⟨PublicPrefix.circuit_assumptions x.fifo.1 ps,Budget.circuit_assumptions x.fifo limit ok.1.1⟩

/-- The native boot setup authenticates the funded queue, exact public prefix and source range. -/
theorem bootCircuit_spec (x : Opening c SP1Field) (ps : List Bytes) : (bootCircuit c ps).Spec x ↔
    (circuit c).Spec x ∧ ps <+: hints x.fifo.1 ∧ InRange (hints x.fifo.1) := by
  apply and_congr_right
  intro checked
  refine and_congr (PublicPrefix.circuit_spec x.fifo.1 ((Suffix.scan_spec x.fifo).mp checked.1.1).1 ps) ?_
  change (Budget.circuit c.nodes c.bytes nativeBudget).Spec x.fifo ↔ _
  rw [Budget.circuit_spec x.fifo nativeBudget checked.1.1]
  change _ ≤ 2^48-1 ↔ _ < 2^48
  omega

/-- Evaluate the same mask, comparison and publication checks as the exported boot circuit. -/
instance bootCircuitDecidable (x : Opening c SP1Field) (ps : List Bytes) (limit : Fin (2^48)) :
    Decidable ((bootCircuit c ps limit).Spec x) :=
  inferInstanceAs (Decidable ((circuit c).Spec x ∧
    (PublicPrefix.circuit c.nodes c.bytes ps).Spec x.fifo.1 ∧ (Budget.circuit c.nodes c.bytes limit).Spec x.fifo))

/-- All address and occupancy assumptions follow from checks on the submitted fields. -/
theorem bootCircuit_assumptions (x : Opening c SP1Field) (ps : List Bytes) (limit : Fin (2^48) := nativeBudget) :
    (bootCircuit c ps limit).Assumptions x := circuit_assumptions x

/-- The three installed tables, in their typed channel roles. -/
structure Tables where
  /-- The initial immutable pointer and length publisher. -/
  nodes : Table SP1Field
  /-- The padded source-word publisher. -/
  words : Table SP1Field
  /-- The initial suffix occupancy publisher. -/
  suffixes : Table SP1Field

/-- Native metadata provider of this FIFO. -/
@[expose] def nodeProvider (xs : List Bytes) : StaticTable.PayloadProvider SP1Field NodeRecord :=
  ⟨sourceTable xs,nodeChannel,fun r h _ => (sourceTable_sound xs r h).1,source_height_lt_uint64 xs⟩

/-- Native word provider with the release inventory bound. -/
@[expose] def wordProvider (xs : List Bytes) : StaticTable.PayloadProvider SP1Field WordRecord :=
  ⟨sourceWordInventory xs,wordChannel,fun r h _ => (sourceWordTable_sound xs r (sourceWordInventory_spec xs r h)).1,
    sourceWord_height_lt_uint64 xs⟩

/-- Native occupancy provider, with the empty root at pointer zero. -/
@[expose] def suffixProvider (xs : List Bytes) : StaticTable.PayloadProvider SP1Field HintNodeOccupancy.Receipt :=
  ⟨HintNodeOccupancy.sourceTable xs,HintNodeOccupancy.channel,fun r h _ => (HintNodeOccupancy.source_sound xs r h).1,
    (HintNodeOccupancy.source_height_bound xs).2⟩

/-- The original native circuits are installed in all three roles. -/
@[expose] def Tables.Installed (ts : Tables) (xs : List Bytes) :=
  ts.nodes.component = source xs ∧ ts.words.component = sourceWord xs ∧ ts.suffixes.component = HintNodeOccupancy.source xs

/-- Physical capacity includes the native padding rows in every provider. -/
@[expose] def Tables.Fits (ts : Tables) (c : Capacity) :=
  ts.nodes.length ≤ c.nodePorts ∧ ts.words.length ≤ c.wordPorts ∧ ts.suffixes.length ≤ c.suffixPorts

/-- Physical row constraints hold in all three tables. -/
@[expose] def Tables.Checked (ts : Tables) := ts.nodes.Constraints ∧ ts.words.Constraints ∧ ts.suffixes.Constraints

/-- Exact signed funding on the three native channels. -/
@[expose] def Opening.Funds (x : Opening c SP1Field) (ts : Tables) :=
  StaticTable.Funds nodeChannel x.nodes ts.nodes ∧ StaticTable.Funds wordChannel x.words ts.words ∧
    StaticTable.Funds HintNodeOccupancy.channel x.suffixes ts.suffixes

/-- Project the actual physical occurrences to the verifier's public capacities. -/
@[expose] def ofTables (c : Capacity) (xs : List Bytes) (ts : Tables) : Opening c SP1Field :=
  ⟨(pack c.nodes c.bytes xs,Suffix.packTotals c.nodes xs),StaticTable.packPorts NodeRecord c.nodePorts ts.nodes,
    StaticTable.packPorts WordRecord c.wordPorts ts.words,StaticTable.packPorts HintNodeOccupancy.Receipt c.suffixPorts ts.suffixes⟩

/-- Extracting from checked native rows preserves every channel balance at any fitting allocation. -/
theorem ofTables_checked (ts : Tables) {xs : List Bytes} (ids : ts.Installed xs) (ok : ts.Checked)
    (space : ts.Fits c) (room : Fits c.nodes c.bytes xs) (range : InRange xs) :
    let x := ofTables c xs ts
    hints x.fifo.1 = xs ∧ (circuit c).Spec x ∧ x.Funds ts := by
  intro x
  have decoded : hints x.fifo.1 = xs := hints_pack room
  have widths : HintNodeOccupancy.SourceEncodable xs := by unfold InRange at range; exact ⟨by omega,by omega⟩
  have node := (nodeProvider xs).table.packPorts_checked nodeChannel (nodeProvider xs).valid (nodeProvider xs).bound
    ts.nodes ids.1 ok.1 space.1
  have word := (wordProvider xs).table.packPorts_checked wordChannel (wordProvider xs).valid (wordProvider xs).bound
    ts.words ids.2.1 ok.2.1 space.2.1
  have suffix := (suffixProvider xs).table.packPorts_checked HintNodeOccupancy.channel (suffixProvider xs).valid (suffixProvider xs).bound
    ts.suffixes ids.2.2 ok.2.2 space.2.2
  refine ⟨decoded,(circuit_spec x (decoded ▸ range)).mpr ?_,node.2,word.2,suffix.2⟩
  refine ⟨(Suffix.scan_iff _ (decoded ▸ widths)).mpr ⟨valid_pack room,?_⟩,decoded ▸ node.1,decoded ▸ word.1,decoded ▸ suffix.1⟩
  rw [decoded]
  rfl

/-- Reconstruct native rows with exactly the funded occurrences of an accepted opening. -/
@[expose] def Opening.realize (x : Opening c SP1Field) (ok : (circuit c).Spec x) (range : InRange (hints x.fifo.1))
    (data : ProverData SP1Field) : Tables :=
  let xs := hints x.fifo.1
  let paid := ((circuit_spec x range).mp ok).2
  ⟨(nodeProvider xs).realize x.nodes paid.1 data,(wordProvider xs).realize x.words paid.2.1 data,
   (suffixProvider xs).realize x.suffixes paid.2.2 data⟩

/-- Every accepted opening materializes all three native providers and preserves the balance of every message. -/
theorem Opening.realize_checked (x : Opening c SP1Field) (ok : (circuit c).Spec x) (range : InRange (hints x.fifo.1))
    (data : ProverData SP1Field) :
    let t := x.realize ok range data
    t.Installed (hints x.fifo.1) ∧ t.Checked ∧ x.Funds t := by
  let xs := hints x.fifo.1
  let paid := ((circuit_spec x range).mp ok).2
  have node := (nodeProvider xs).realize_checked x.nodes paid.1 data
  have word := (wordProvider xs).realize_checked x.words paid.2.1 data
  have suffix := (suffixProvider xs).realize_checked x.suffixes paid.2.2 data
  exact ⟨⟨node.1,word.1,suffix.1⟩,⟨node.2.1,word.2.1,suffix.2.1⟩,node.2.2.2.2,word.2.2.2.2,suffix.2.2.2.2⟩

end SP1Clean.HostHintQueue.PrivateSource.Providers
