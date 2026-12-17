module

public import SP1Clean.FormalModel.Contracts.StockGlobalInteraction
public import SP1Clean.Semantics.Execution.LoadedWords

/-! # The released program's initial global digest

Program setup absorbs every loaded word and, for untrusted programs, each mapped page.
SP1 tries offsets in increasing order, lifts the first admissible hash to a receive point,
and subtracts it from the digest offset using the complete elliptic-curve group law.
-/

public section

namespace SP1Clean.FormalModel.StockProgramSetup

open Septic StockGlobalSum StockGlobalInteraction

/-- Complete setup addition starts at the offset and subtracts every lifted contribution.
A failed lift or a final point at infinity has no affine key encoding. -/
@[expose] def initial? (messages : List Message) : Option Coords :=
  (liftedSum? messages).bind fun total => affine? (offsetPoint - total)

/-- Parallel iteration of the two Rust hash maps can enumerate entries in any order. -/
theorem initial?_perm {xs ys : List Message} (h : xs.Perm ys) : initial? xs = initial? ys := by
  simp only [initial?,liftedSum?_perm h]

theorem initial?_eq_some_iff (messages : List Message) (d : Coords) :
    initial? messages = some d ↔ ∃ points, messages.mapM lift? = some points ∧
      Represents d (offsetPoint - points.sum) := by
  unfold initial? liftedSum?
  cases h : messages.mapM lift? <;> simp [affine?_eq_some_iff]

/-- The loader supplies a page map exactly when untrusted execution is enabled.
An enabled program can have an empty map. Keys use the released 36-bit page-index space. -/
abbrev ProtectionImage := Option (Std.TreeMap (BitVec 36) (BitVec 8))

/-- Hash inputs read by the released program setup, including occupied zero words. -/
@[expose] def messages (image : Semantics.ProgramImage) (pages : ProtectionImage) : List Message :=
  let words := image.loadedWordMap.map fun (address,word) => memoryMessage address word
  words ++ (pages.toList.flatMap fun t => t.toList.map fun (page,mask) => pageMessage page.toNat mask)

/-- Open the program-dependent global fields of a machine key on the supplied loader data. -/
@[expose] def opensSetup {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) : Bool :=
  key.untrusted_config.enable_untrusted_programs == (if pages.isSome then 1 else 0) &&
    decide (initial? (messages image pages) = some (coords key.initial_global_cumulative_sum))

theorem opensSetup_iff {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) :
    opensSetup image pages key = true ↔
      key.untrusted_config.enable_untrusted_programs = (if pages.isSome then 1 else 0) ∧
      ∃ points, (messages image pages).mapM lift? = some points ∧
        Represents (coords key.initial_global_cumulative_sum) (offsetPoint - points.sum) := by
  simp only [opensSetup,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,initial?_eq_some_iff]


private theorem lifted_append {xs ys : List Message} {a b : curve.Point}
    (left : liftedSum? xs = some a) (right : liftedSum? ys = some b) :
    liftedSum? (xs ++ ys) = some (a + b) := by
  obtain ⟨as,ha,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨bs,hb,rfl⟩ := Option.map_eq_some_iff.mp right
  simp [liftedSum?, List.mapM_append, ha, hb]

private theorem shard_points {shards : List Interactions} {records : List (SP1PublicValues F)}
    (opened : List.Forall₂ Interactions.Realizes shards records) :
    ∃ points incoming outgoing,
      List.Forall₂ (fun v P => Represents (coords v.global_cumulative_sum) P) records points ∧
      liftedSum? (shards.flatMap Interactions.received) = some incoming ∧
      liftedSum? (shards.flatMap Interactions.sent) = some outgoing ∧
      (points.map (· - offsetPoint)).sum = incoming - outgoing := by
  induction opened with
  | nil => exact ⟨[],0,0,.nil,rfl,rfl,by simp⟩
  | @cons shard record _ _ head _ ih =>
    obtain ⟨_,rs,ss,hr,hs,rep⟩ := head
    obtain ⟨ps,r,s,aligned,rin,sout,total⟩ := ih
    refine ⟨_ :: ps,rs.sum+r,ss.sum+s,.cons rep aligned,
      lifted_append (by simp [liftedSum?,hr]) rin, lifted_append (by simp [liftedSum?,hs]) sout,?_⟩
    simp only [List.map_cons, List.sum_cons, total]
    abel

/-- For an opened key and records, the released curve check is exactly equality of
the lifted receive total and the combined setup and send total, subject to the record
bound and its ordered addition gates. Both lifted totals exist by the openings. -/
theorem check_iff_message_sums {D : Type} (key : SP1MachineVerifyingKey F D) (setup : List Message)
    {shards : List Interactions} {records : List (SP1PublicValues F)}
    (keyed : initial? setup = some (coords key.initial_global_cumulative_sum))
    (opened : List.Forall₂ Interactions.Realizes shards records) :
    check key records = true ↔ records.length < 2^24 ∧ (scan (coords key.initial_global_cumulative_sum) records).isSome ∧
      liftedSum? (shards.flatMap Interactions.received) = liftedSum? (setup ++ shards.flatMap Interactions.sent) := by
  obtain ⟨starts,hashed,initial⟩ := (initial?_eq_some_iff ..).mp keyed
  obtain ⟨ps,r,s,aligned,rin,sout,total⟩ := shard_points opened
  have joined := lifted_append (show liftedSum? setup = some starts.sum by simp [liftedSum?,hashed]) sout
  rw [check_iff_group key initial aligned, total, rin, joined, Option.some.injEq]
  have identity : offsetPoint - starts.sum + (r-s) = offsetPoint ↔ r = starts.sum+s := by
    constructor <;> intro eq <;> linear_combination (norm := abel) eq
  rw [identity]

/-- Once every signed message is paired, the released Global check needs only its record
bound and the defined ordered curve additions. The key accounts for each preprocessed
word or page exactly once, even when different shards repeat a message. -/
theorem check_of_balanced_messages {D : Type} (key : SP1MachineVerifyingKey F D) (setup : List Message)
    {shards : List Interactions} {records : List (SP1PublicValues F)}
    (keyed : initial? setup = some (coords key.initial_global_cumulative_sum))
    (opened : List.Forall₂ Interactions.Realizes shards records)
    (balance : (shards.flatMap Interactions.received).Perm (setup ++ shards.flatMap Interactions.sent)) :
    check key records = true ↔ records.length < 2^24 ∧ (scan (coords key.initial_global_cumulative_sum) records).isSome := by
  simp only [check_iff_message_sums key setup keyed opened, liftedSum?_perm balance, eq_self, and_true]

end SP1Clean.FormalModel.StockProgramSetup
