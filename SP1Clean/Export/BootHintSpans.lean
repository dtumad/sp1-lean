module

public import SP1Clean.Native.Operations.AddressSum
public import SP1Clean.Math.SP1Field

/-! # Offsets of hint nodes in a tape with one marker per buffer

Native pointer order is the reverse of queue order. From the high pointer
down, each real row consumes its marker and then its bytes. Empty buffers
advance by one. Padding advances by zero. Both additions use the existing
nonwrapping address circuit.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintSpans

open Circuit

/-- The data length and the two exclusive offsets on a single node. -/
structure Span (F : Type) where
  /-- Unpadded byte count in this buffer. -/
  bytes : fields 3 F
  /-- First position following the marker. -/
  body : fields 3 F
  /-- First position following the last byte. -/
  stop : fields 3 F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Span

/-- The highest physical slot starts at offset zero. -/
@[expose] def start : List (Span SP1Field) → fields 3 SP1Field
  | [] => Address.ofNat 0
  | s :: _ => s.stop

/-- Equations on two neighboring rows. A disabled row has zero length. -/
@[expose] def Step (add : AddressSum.Inputs SP1Field → Prop) (prior : fields 3 SP1Field) (tag : SP1Field) (s : Span SP1Field) : Prop :=
  add ⟨prior, #v[tag, 0, 0], s.body⟩ ∧ add ⟨s.body, s.bytes, s.stop⟩ ∧
    ∀ j : Fin 3, (1 - tag) * s.bytes[j.val] = 0

/-- The recursion is over two arrays of the same public length. Only the bits
of the prefix mask distinguish live nodes from the padding. -/
@[expose] def Scan (add : AddressSum.Inputs SP1Field → Prop) : List SP1Field → List (Span SP1Field) → Prop
  | [], [] => True
  | flag :: fs, s :: ss => Step add (start ss) flag s ∧ Scan add fs ss
  | _, _ => False

/-- Total marker and data positions, for a list of lengths in either order. -/
@[expose] def total (ks : List Nat) := ks.length + ks.sum

private theorem total_cons (k : Nat) (ks : List Nat) : total (k :: ks) = total ks + 1 + k := by
  simp only [total, List.length_cons, List.sum_cons]
  omega

/-- Endpoints for a row with a known predecessor offset. -/
@[expose] def row (i k : Nat) : Span SP1Field :=
  ⟨Address.ofNat k, Address.ofNat (i + 1), Address.ofNat (i + 1 + k)⟩

/-- A disabled position consumes neither a marker nor data. -/
@[expose] def blank : Span SP1Field := ⟨Address.ofNat 0, Address.ofNat 0, Address.ofNat 0⟩

/-- List of nodes in physical order, followed by all remaining slots. -/
@[expose] def schedule (pad : Nat) : List Nat → List (Span SP1Field)
  | [] => List.replicate pad blank
  | k :: ks => row (total ks) k :: schedule pad ks

@[simp] theorem schedule_length (pad : Nat) (ks : List Nat) :
    (schedule pad ks).length = ks.length + pad := by
  induction ks with
  | nil => simp [schedule]
  | cons k ks ih => simp [schedule, ih, Nat.succ_add]

private theorem start_schedule (pad : Nat) (ks : List Nat) :
    start (schedule pad ks) = Address.ofNat (total ks) := by
  cases ks with
  | nil => cases pad <;> rfl
  | cons k ks => rw [total_cons]; rfl

private theorem plus {i j : Nat} {r : fields 3 SP1Field}
    (hi : i < 2^48) (hj : j < 2^48)
    (ok : AddressSum.Spec ⟨Address.ofNat i, Address.ofNat j, r⟩) :
    i + j < 2^48 ∧ r = Address.ofNat (i + j) := by
  have valid : Address.Bounded r := ok.2.2.1
  have eq : Address.toNat r = i + j := by
    simpa only [Address.toNat_ofNat _ hi, Address.toNat_ofNat _ hj] using ok.2.2.2
  rw [← eq]
  exact ⟨Address.toNat_lt valid, (Address.ofNat_toNat valid).symm⟩

private theorem disabled (s : Span SP1Field) :
    Step AddressSum.Spec (Address.ofNat 0) 0 s ↔ s = blank := by
  have off : (#v[(0 : SP1Field), 0, 0] : fields 3 SP1Field) = Address.ofNat 0 := by
    simp [Address.ofNat]
  rw [Step, off]
  constructor
  · rintro ⟨body, stop, len⟩
    have zero : s.bytes = Address.ofNat 0 := by
      rw [Address.ofNat_zero]
      exact Vector.ext fun j h => by simpa using len ⟨j,h⟩
    have b : s.body = Address.ofNat 0 := (plus (by decide) (by decide) body).2
    rw [b, zero] at stop
    have z : s.stop = Address.ofNat 0 := (plus (by decide) (by decide) stop).2
    cases s
    simp only [blank, Span.mk.injEq]
    exact ⟨zero, b, z⟩
  · rintro rfl
    exact ⟨AddressSum.spec_ofNat 0 0 (by decide), AddressSum.spec_ofNat 0 0 (by decide),
      fun _ => by simp [blank, Address.ofNat_zero]⟩

private theorem enabled (s : Span SP1Field) (i : Nat) (hi : i < 2^48) :
    Step AddressSum.Spec (Address.ofNat i) 1 s ↔ ∃ k, i + 1 + k < 2^48 ∧ s = row i k := by
  have one : (#v[(1 : SP1Field), 0, 0] : fields 3 SP1Field) = Address.ofNat 1 := by
    norm_num [Address.ofNat]
  rw [Step, one]
  constructor
  · rintro ⟨body, stop, _⟩
    obtain ⟨room, b⟩ := plus hi (by decide) body
    have len : Address.Bounded s.bytes := stop.2.1
    have eq := Address.ofNat_toNat len
    have aligned : AddressSum.Spec
        ⟨Address.ofNat (i + 1), Address.ofNat (Address.toNat s.bytes), s.stop⟩ := by
      rw [eq, ← b]
      exact stop
    obtain ⟨bound, endAt⟩ := plus room (Address.toNat_lt len) aligned
    refine ⟨Address.toNat s.bytes, bound, ?_⟩
    cases s
    simp only [row, Span.mk.injEq]
    exact ⟨eq.symm, b, endAt⟩
  · rintro ⟨k, bound, rfl⟩
    exact ⟨AddressSum.spec_ofNat i 1 (by omega), AddressSum.spec_ofNat (i+1) k bound,
      fun _ => by simp⟩

private theorem inactive (pad : Nat) (ss : List (Span SP1Field)) :
    Scan AddressSum.Spec (List.replicate pad 0) ss ↔ ss = List.replicate pad blank := by
  induction pad generalizing ss with
  | zero => cases ss <;> simp [Scan]
  | succ pad ih =>
    cases ss with
    | nil => simp [List.replicate_succ, Scan]
    | cons s ss =>
      rw [List.replicate_succ, Scan, ih, List.replicate_succ, List.cons.injEq]
      apply and_congr_left
      rintro rfl
      have start0 : start (List.replicate pad blank) = Address.ofNat 0 := by cases pad <;> rfl
      rw [start0, disabled]

/-- Exact recovery with no assumption on the submitted spans or their offsets. -/
theorem scan_iff (count pad : Nat) (ss : List (Span SP1Field)) :
    Scan AddressSum.Spec (List.replicate count 1 ++ List.replicate pad 0) ss ↔
      ∃ ks, ks.length = count ∧ total ks < 2^48 ∧ ss = schedule pad ks := by
  induction count generalizing ss with
  | zero =>
    simp [inactive, schedule, total]
  | succ n ih =>
    constructor
    · intro ok
      rw [List.replicate_succ, List.cons_append] at ok
      cases ss with
      | nil => exact False.elim ok
      | cons s ss =>
        rw [Scan, ih] at ok
        obtain ⟨step, ks, len, fit, rfl⟩ := ok
        rw [start_schedule, enabled s _ fit] at step
        obtain ⟨k, room, rfl⟩ := step
        exact ⟨k :: ks, by simp [len], by rw [total_cons]; exact room, rfl⟩
    · rintro ⟨ks, len, fit, rfl⟩
      cases ks with
      | nil => simp at len
      | cons k ks =>
        rw [total_cons] at fit
        have bound : total ks < 2^48 := by omega
        rw [List.replicate_succ, List.cons_append, schedule, Scan, ih,
          start_schedule, enabled _ _ bound]
        exact ⟨⟨k, fit, rfl⟩, ks, Nat.succ.inj len, bound, rfl⟩

end SP1Clean.Export.BootHintSpans
