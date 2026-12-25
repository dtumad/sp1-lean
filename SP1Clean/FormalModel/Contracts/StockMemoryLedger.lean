module

public import SP1Clean.FormalModel.Contracts.StockExecutionChain
public import SP1Clean.Math.SP1Field

/-! # Opening the released Core global memory and page cursors

A record may contain both CPU work and global events, or just one of the four global
streams. The address indices restart in each physical table. The public cursors carry
the last key across records, including records where that stream is empty.
-/

public section

deriving instance DecidableEq for SP1Clean.SP1MProtectPublicValues

namespace SP1Clean

/-- Static public-values AIR conditions on the machine key. Disabled handlers have
zero trap slots, and a supervisor has neither an active handler nor an untrusted region. -/
@[expose] def SP1UntrustedConfig.checkAir {p : Nat} (layout : SP1PublicValuesLayout) (cfg : SP1UntrustedConfig (ZMod p)) : Bool :=
  let enabled := cfg.enable_untrusted_programs
  (enabled == 0 || enabled == 1) && match layout, cfg.mprotect with
    | .base, none => true
    | .mprotect, some ext =>
      let fits := fun word : SP1Word48 (ZMod p) => word.toList.all (fun limb => decide (limb.val < 2^16))
      let off := ext.enable_trap_handler == 0
      (off || ext.enable_trap_handler == 1) && ext.trap_context.toList.all fits && ext.untrusted_memory.toList.all fits &&
        (enabled != 0 || (off && ext.untrusted_memory == .replicate 2 (.replicate 3 0))) &&
        (!off || ext.trap_context == .replicate 3 (.replicate 3 0))
    | _, _ => false

/-- The executable AIR check enforces the key layout and address ranges as well
as the two disabled-mode gates on the optional fields. -/
theorem SP1UntrustedConfig.checkAir_iff {p : Nat} (layout : SP1PublicValuesLayout) (cfg : SP1UntrustedConfig (ZMod p)) :
    cfg.checkAir layout = true ↔ cfg.WellFormed layout ∧ ∀ ext, cfg.mprotect = some ext →
      (cfg.enable_untrusted_programs = 0 → ext.enable_trap_handler = 0 ∧ ext.untrusted_memory = .replicate 2 (.replicate 3 0)) ∧
      (ext.enable_trap_handler = 0 → ext.trap_context = .replicate 3 (.replicate 3 0)) := by
  obtain ⟨flag,ext⟩ := cfg
  cases layout <;> cases ext <;>
    simp only [checkAir,WellFormed,FieldBool,SP1Word48.WellFormed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] <;>
    simp
  tauto

end SP1Clean

namespace SP1Clean.FormalModel.StockMemoryLedger

/-- Four ordered streams consumed by the global memory and page-protection tables. -/
inductive Lane | init | finalize | pageInit | pageFinalize
  deriving DecidableEq

/-- A released global event. For page tables the key is a page index and the value is the protection mask. -/
structure Event where
  /-- Guest byte address, register index, or page index according to the stream. -/
  key : Nat
  /-- Word contents or ELF page permissions. -/
  value : Nat
  /-- Full SP1 last-access timestamp (zero for initialization). -/
  clock : Nat
  deriving DecidableEq, Repr

/-- The active global events attributed to one proof record. -/
abbrev Rows := Lane → List Event

private def lanes := [Lane.init, .finalize, .pageInit, .pageFinalize]

private def Lane.page : Lane → Bool
  | .pageInit | .pageFinalize => true
  | _ => false

/-- Memory keys use 16/16/16 little-endian limbs. Page indices use 4/16/16 so
shifting the low limb left by twelve reconstructs an aligned address. -/
@[expose] def Lane.encode (lane : Lane) (n : Nat) : SP1Word48 SP1Field :=
  match lane with
  | .init | .finalize => Address.ofNat n
  | .pageInit | .pageFinalize =>
    #v[(n % 16 : Nat), (n / 16 % 65536 : Nat), (n / 2 ^ 20 % 65536 : Nat)]

/-- Incoming cursor in the released public record for the given table. -/
@[expose] def previous (v : SP1PublicValues SP1Field) : Lane → SP1Word48 SP1Field
  | .init => v.previous_init_addr
  | .finalize => v.previous_finalize_addr
  | .pageInit => v.previous_init_page_idx
  | .pageFinalize => v.previous_finalize_page_idx

/-- Outgoing cursor in the released public record for the given table. -/
@[expose] def outgoing (v : SP1PublicValues SP1Field) : Lane → SP1Word48 SP1Field
  | .init => v.last_init_addr
  | .finalize => v.last_finalize_addr
  | .pageInit => v.last_init_page_idx
  | .pageFinalize => v.last_finalize_page_idx

/-- Number of active rows claimed by the given global table. -/
@[expose] def count (v : SP1PublicValues SP1Field) : Lane → SP1Field
  | .init => v.global_init_count
  | .finalize => v.global_finalize_count
  | .pageInit => v.global_page_prot_init_count
  | .pageFinalize => v.global_page_prot_finalize_count

/-- The last key in this batch, carrying the incoming key across an empty batch. -/
@[expose] def after (start : Nat) (events : List Event) : Nat :=
  (events.getLast?.map Event.key).getD start

private def eventValid (lane : Lane) (e : Event) : Bool :=
  (if lane.page then decide (e.key < 2^36 ∧ e.value < 8) else decide (e.key < 2^48 ∧ e.value < 2^64)) &&
    decide (e.clock < 2^48) && match lane with
    | .init => e.clock == 0 && (e.key != 0 || e.value == 0)
    | .finalize => e.key != 0 || e.value == 0
    | .pageInit => e.clock == 0 && e.value == 6
    | .pageFinalize => true

/-- Admissible ordered table of event keys. The first memory table starts with x0. A
real table ending at zero would send a cleared comparison flag to a public endpoint
requiring one. Empty tables simply pass their cursor. -/
def validBatch (layout : SP1PublicValuesLayout) (enabled : SP1Field) (lane : Lane)
    (start : Nat) (events : List Event) : Bool :=
  decide (events.length < SP1Prime) && events.all (eventValid lane) &&
    decide ((events.map Event.key).IsChain (· < ·)) &&
    match events with
    | [] => true
    | first :: _ =>
      (if lane.page then decide (layout = .mprotect) && enabled == 1 else true) &&
      (if start = 0 then lane.page || first.key == 0 else decide (start < first.key)) && after start events != 0

/-- Compare both public cursors and the natural event count to one opened table. -/
@[expose] def opensLane (layout : SP1PublicValuesLayout) (v : SP1PublicValues SP1Field) (lane : Lane)
    (start : Nat) (events : List Event) : Bool :=
  previous v lane == lane.encode start && outgoing v lane == lane.encode (after start events) &&
    (count v lane).val == events.length && validBatch layout v.is_untrusted_programs_enabled lane start events

/-- Cursor continuity, proof nonce, verifying-key configuration and the initial zeros
on the unique marked first execution shard. -/
def opensRecord (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (start : Lane → Nat) (rows : Rows) (v : SP1PublicValues SP1Field) : Bool :=
  v.proof_nonce == nonce && v.is_untrusted_programs_enabled == config.enable_untrusted_programs &&
    decide (v.mprotect = config.mprotect) &&
    lanes.all fun lane => (v.is_first_execution_shard != 1 || start lane == 0) &&
      opensLane layout v lane (start lane) (rows lane)

/-- Update each lane with the last address in its own batch. -/
def advance (start : Lane → Nat) (rows : Rows) (lane : Lane) := after (start lane) (rows lane)

/-- Check a sequence of physical event batches with independently chosen shard cuts. -/
@[expose] def scan (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (start : Lane → Nat) : List Rows → List (SP1PublicValues SP1Field) → Bool
  | [], [] => start .init != 0 && start .finalize != 0
  | r :: rs, v :: vs => opensRecord layout config nonce start r v && scan layout config nonce (advance start r) rs vs
  | _, _ => false

/-- The proof fixes a single nonce in its first record. The key fixes the configuration. -/
@[expose] def check (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field)
    (rows : List Rows) (records : List (SP1PublicValues SP1Field)) : Bool :=
  config.checkAir layout && records.head?.any fun first => scan layout config first.proof_nonce (fun _ => 0) rows records

/-- A successful check binds every public count as a natural number, both physical
cursor words, the nonce, and the verifier configuration on each shard. -/
theorem opensRecord_fields {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4}
    {start : Lane → Nat} {r : Rows} {v : SP1PublicValues SP1Field} (ok : opensRecord layout config nonce start r v = true) :
    v.proof_nonce = nonce ∧ v.is_untrusted_programs_enabled = config.enable_untrusted_programs ∧
      v.mprotect = config.mprotect ∧ ∀ lane, previous v lane = lane.encode (start lane) ∧
      outgoing v lane = lane.encode (after (start lane) (r lane)) ∧ (count v lane).val = (r lane).length := by
  simp only [opensRecord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1.1, ok.1.1.2, ok.1.2, fun lane => ?_⟩
  have mem : lane ∈ lanes := by cases lane <;> decide
  have step := (ok.2 lane mem).2
  simp only [opensLane, Bool.and_eq_true, beq_iff_eq] at step
  exact ⟨step.1.1.1, step.1.1.2, step.1.2⟩

/-- The natural cursor after an arbitrary prefix of submitted batches. -/
def cursor (start : Lane → Nat) (rs : List Rows) : Lane → Nat := rs.foldl advance start

private theorem after_lt {layout : SP1PublicValuesLayout} {enabled : SP1Field}
    {lane : Lane} {start : Nat} {events : List Event}
    (valid : validBatch layout enabled lane start events = true)
    (bound : start < 2^48) : after start events < 2^48 := by
  unfold after
  cases last : events.getLast? with
  | none => exact bound
  | some e =>
    simp only [validBatch, Bool.and_eq_true] at valid
    have all := valid.1.1.2
    have one := List.all_eq_true.mp all e (List.mem_of_getLast? last)
    simp only [eventValid, Bool.and_eq_true] at one
    have small := one.1.1
    change e.key < 2^48
    split at small
    · exact lt_trans (of_decide_eq_true small).1 (by decide)
    · exact (of_decide_eq_true small).1

/-- Read all four cursors, including the narrower low limbs of page indices. -/
@[expose] def encodeCursors (atKey : Lane → Nat) : Lane → SP1Word48 SP1Field :=
  fun lane => lane.encode (atKey lane)

/-- A successful scan carries all four cursors and one nonce through the same cuts.
The bounds refer to the original natural keys, before field encoding. -/
theorem scan_cursors {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field}
    {nonce : Vector SP1Field 4} {start : Lane → Nat} {batches : List Rows}
    {records : List (SP1PublicValues SP1Field)}
    (ok : scan layout config nonce start batches records = true)
    (bound : ∀ lane, start lane < 2^48) :
    (encodeCursors start, nonce) :: records.map (fun v => (outgoing v, v.proof_nonce)) =
      records.map (fun v => (previous v, v.proof_nonce)) ++
        [(encodeCursors (cursor start batches), nonce)] ∧
    (∀ lane, cursor start batches lane < 2^48) ∧
    ∀ v ∈ records, v.is_untrusted_programs_enabled = config.enable_untrusted_programs ∧
      v.mprotect = config.mprotect := by
  induction batches generalizing start records with
  | nil =>
    cases records with
    | nil => exact ⟨rfl, bound, by simp⟩
    | cons => contradiction
  | cons r rs ih =>
    cases records with
    | nil => contradiction
    | cons v vs =>
      rw [scan, Bool.and_eq_true] at ok
      obtain ⟨opened, rest⟩ := ok
      obtain ⟨same, enabled, protect, fields⟩ := opensRecord_fields opened
      have before : previous v = encodeCursors start := funext fun l => (fields l).1
      have afterRow : outgoing v = encodeCursors (advance start r) :=
        funext fun l => (fields l).2.1
      have bounded (l : Lane) : advance start r l < 2^48 := by
        have mem : l ∈ lanes := by cases l <;> decide
        simp only [opensRecord, Bool.and_eq_true, List.all_eq_true, opensLane] at opened
        exact after_lt (opened.2 l mem).2.2 (bound l)
      obtain ⟨links, small, configTail⟩ := ih rest bounded
      refine ⟨?_, small, List.forall_mem_cons.mpr ⟨⟨enabled, protect⟩, configTail⟩⟩
      rw [List.map_cons, List.map_cons, List.cons_append, before, same, afterRow]
      exact congrArg _ links

/-- Open any one submitted shard after any prefix, including an empty prefix. -/
theorem scan_at {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4}
    {start : Lane → Nat} {pre post : List Rows} {r : Rows} {records : List (SP1PublicValues SP1Field)}
    (ok : scan layout config nonce start (pre ++ r :: post) records = true) :
    ∃ v, records[pre.length]? = some v ∧ opensRecord layout config nonce (cursor start pre) r v = true := by
  induction pre generalizing start records with
  | nil =>
    cases records with
    | nil => contradiction
    | cons v vs => exact ⟨v,rfl,(Bool.and_eq_true_iff.mp ok).1⟩
  | cons head rest ih =>
    cases records with
    | nil => contradiction
    | cons v vs => exact ih (Bool.and_eq_true_iff.mp ok).2

/-- The last memory address in both complete streams must be nonzero. -/
theorem scan_terminal {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4}
    {start : Lane → Nat} {rs : List Rows} {records : List (SP1PublicValues SP1Field)}
    (ok : scan layout config nonce start rs records = true) :
    records.length = rs.length ∧ cursor start rs .init ≠ 0 ∧ cursor start rs .finalize ≠ 0 := by
  induction rs generalizing start records with
  | nil => cases records <;> simp_all [scan, cursor]
  | cons r rs ih =>
    cases records with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨len, left, right⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      exact ⟨congrArg Nat.succ len,left,right⟩

/-- Fill exactly the fields owned by the global tables, the proof nonce and the key
configuration. The caller chooses the allocation of real events to records. -/
@[expose] def write (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4) (start : Lane → Nat)
    (r : Rows) (v : SP1PublicValues SP1Field) : SP1PublicValues SP1Field :=
  let endKey := advance start r
  {v with previous_init_addr := Lane.init.encode (start .init), last_init_addr := Lane.init.encode (endKey .init)
          previous_finalize_addr := Lane.finalize.encode (start .finalize), last_finalize_addr := Lane.finalize.encode (endKey .finalize)
          previous_init_page_idx := Lane.pageInit.encode (start .pageInit), last_init_page_idx := Lane.pageInit.encode (endKey .pageInit)
          previous_finalize_page_idx := Lane.pageFinalize.encode (start .pageFinalize), last_finalize_page_idx := Lane.pageFinalize.encode (endKey .pageFinalize)
          global_init_count := (r .init).length, global_finalize_count := (r .finalize).length
          global_page_prot_init_count := (r .pageInit).length, global_page_prot_finalize_count := (r .pageFinalize).length
          proof_nonce := nonce, is_untrusted_programs_enabled := config.enable_untrusted_programs, mprotect := config.mprotect }

/-- The admissibility of event batches and first markers, independent of supplied cursor fields. -/
@[expose] def ValidCuts (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (start : Lane → Nat) :
    List (Rows × SP1PublicValues SP1Field) → Prop
  | [] => start .init ≠ 0 ∧ start .finalize ≠ 0
  | (r,v) :: rest =>
    (∀ lane, (v.is_first_execution_shard = 1 → start lane = 0) ∧
      validBatch layout config.enable_untrusted_programs lane (start lane) (r lane) = true) ∧
      ValidCuts layout config (advance start r) rest

/-- Publish one initialized or continued global record for every event batch. -/
@[expose] def attach (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4) (start : Lane → Nat) :
    List (Rows × SP1PublicValues SP1Field) → List (SP1PublicValues SP1Field)
  | [] => []
  | (r,v) :: rest => write config nonce start r v :: attach config nonce (advance start r) rest

private theorem opens_write (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (start : Lane → Nat) (r : Rows) (v : SP1PublicValues SP1Field) :
    opensRecord layout config nonce start r (write config nonce start r v) = true ↔
      ∀ lane, (v.is_first_execution_shard = 1 → start lane = 0) ∧
        validBatch layout config.enable_untrusted_programs lane (start lane) (r lane) = true := by
  have one (lane : Lane) : opensLane layout (write config nonce start r v) lane (start lane) (r lane) = true ↔
      validBatch layout config.enable_untrusted_programs lane (start lane) (r lane) = true := by
    by_cases small : (r lane).length < SP1Prime
    · cases lane <;> simp_all [opensLane, previous, outgoing, count, write, advance]
    · have invalid : validBatch layout config.enable_untrusted_programs lane (start lane) (r lane) = false := by simp [validBatch, small]
      simp [opensLane, show (write config nonce start r v).is_untrusted_programs_enabled = config.enable_untrusted_programs from rfl, invalid]
  simp only [opensRecord, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, one,
    show (write config nonce start r v).is_first_execution_shard = v.is_first_execution_shard from rfl]
  have every (lane : Lane) : lane ∈ lanes := by cases lane <;> decide
  simp [write, every, or_iff_not_imp_left]

/-- Completeness and soundness of emitting the four public global tables at arbitrary valid
record cuts. The equivalence includes empty records, packed CPU/global records and page-only records. -/
theorem scan_attach (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (start : Lane → Nat) (rs : List (Rows × SP1PublicValues SP1Field)) :
    scan layout config nonce start (rs.map Prod.fst) (attach config nonce start rs) = true ↔ ValidCuts layout config start rs := by
  induction rs generalizing start with
  | nil => simp [scan, attach, ValidCuts]
  | cons pair rest ih => obtain ⟨r,v⟩ := pair; simp [attach, scan, opens_write, ih, ValidCuts]

end SP1Clean.FormalModel.StockMemoryLedger
