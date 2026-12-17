module

public import SP1Clean.Native.Chips.Keccak.Controller
public import SP1Clean.Native.Chips.Keccak.PermutationTable
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Semantics.Host.Keccak

/-! # Filling a supervisor controller row from the guest memory and prior access times -/

public section

namespace SP1Clean.Native.Keccak.Controller
open Specs.Keccak256
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 24 < p)]

local instance : Fact (2 ^ 16 < p) := ⟨by have := large.out; omega⟩

/-- The linear lane index uses x as the fast coordinate of the Keccak state. -/
def laneWord (state : Lanes) (i : Fin 25) : ℕ :=
  (state ⟨i.val % 5, by omega⟩ ⟨i.val / 5, by omega⟩).toNat

/-- Read all input lanes before filling any output lane. Every write uses its own read as predecessor. -/
@[expose] def populateWords (initial finalState : Lanes) (ptr clk : ℕ) (previous : Fin 25 → ℕ) : Inputs (ZMod p) :=
  { clkHigh := (clk >>> 24 : ℕ)
    clkLow := (clk % 2 ^ 24 : ℕ)
    stateAddr := AddressGuard.populate (Address.ofNat ptr)
    addrs := Vector.ofFn fun i => ⟨Address.ofNat (ptr + 8 * i.val)⟩
    real := 1
    reads := Vector.ofFn fun i => TraceGen.memoryAccessCols (laneWord initial i) (previous i) clk
    writes := Vector.ofFn fun i => TraceGen.memoryAccessCols (laneWord initial i) clk (clk + 1)
    finalValue := Vector.ofFn fun i => TraceGen.wordOfNat (laneWord finalState i) }

/-- Fill a live row from guest memory, using the permutation to compute its final words. -/
@[expose] def populate (memory : Semantics.ByteMemory) (ptr clk : ℕ) (previous : Fin 25 → ℕ) : Inputs (ZMod p) :=
  let initial := Semantics.Keccak.input memory ptr
  populateWords initial (Semantics.Keccak.permute initial) ptr clk previous

omit [Fact p.Prime] large in
private theorem wordOfNat_lane (lane : BitVec 64) :
    TraceGen.wordOfNat (p := p) lane.toNat = limbsOfLane lane := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [TraceGen.wordOfNat, limbsOfLane, Nat.shiftRight_eq_div_pow]
  | n + 4, h => omega

omit [Fact p.Prime] large in
private theorem flatten_words (state : Lanes) :
    (Vector.ofFn fun i => TraceGen.wordOfNat (p := p) (laneWord state i)).flatten = limbColumns state := by
  ext i hi
  simp only [Vector.getElem_flatten, Vector.getElem_ofFn, laneWord, wordOfNat_lane, limbColumns, Nat.div_div_eq_div_mul]

omit large in
/-- The concrete RAM words of the controller form the exact initial and final round messages. -/
theorem populateWords_endpoints (initial result : Lanes) (ptr clk : ℕ) (previous : Fin 25 → ℕ) :
    let row := populateWords (p := p) initial result ptr clk previous
    startMsg row = Permute.endpoint row.clkHigh row.clkLow row.stateAddr.addr 0 initial ∧
    stopMsg row = Permute.endpoint row.clkHigh row.clkLow row.stateAddr.addr 24 result := by
  dsimp only
  simp only [startMsg, stopMsg, Permute.endpoint, Nat.cast_zero, Nat.cast_ofNat]
  constructor
  · apply congrArg (Permute.Message.mk _ _ _ _)
    change ((Vector.ofFn fun i => TraceGen.memoryAccessCols (p := p) (laneWord initial i) (previous i) clk).map
      (·.prev_value)).flatten = _
    rw [Vector.map_ofFn]
    exact flatten_words initial
  · exact congrArg (Permute.Message.mk _ _ _ _) (flatten_words result)

private theorem discipline (base : ℕ) (window : base + 4 < 2 ^ 24) :
    Readers.ClkDiscipline (base : ZMod p) 1 := by
  intro delta k eq small _
  have hp := large.out
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt (show base < p by omega), eq]; omega),
    ZMod.val_natCast_of_lt (show base < p by omega), eq]
  omega

theorem populateWords_contract (initial finalState : Lanes) (ptr clk : ℕ) (previous : Fin 25 → ℕ)
    (aligned : ptr % 8 = 0) (lower : 2 ^ 16 ≤ ptr) (upper : ptr + 200 < 2 ^ 48)
    (phase : clk % 8 = 1) (clock : clk < 2 ^ 48) (earlier : ∀ i, previous i < clk) :
    Assumptions (populateWords (p := p) initial finalState ptr clk previous) ∧ Spec (populateWords (p := p) initial finalState ptr clk previous) := by
  have hp := large.out
  have inside : ptr < 2 ^ 48 := by omega
  have window := TraceGen.clk_window_of_mod phase
  have phaseLow : (clk % 2 ^ 24) % 8 = 1 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 24)]
  have count : clk - 1 + 1 = clk := by omega
  have predLow : (clk - 1) % 2 ^ 24 + 1 = clk % 2 ^ 24 := by omega
  have predHigh : (clk - 1) >>> 24 = clk >>> 24 := by simp only [Nat.shiftRight_eq_div_pow]; omega
  have shifted : ((clk % 2 ^ 24 : ℕ) : ZMod p) - 1 = (((clk - 1) % 2 ^ 24 : ℕ) : ZMod p) := by
    exact sub_eq_iff_eq_add.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod p) predLow.symm)
  have base := Address.bounded_ofNat (p := p) ptr
  have packed := Address.toNat_ofNat (p := p) ptr inside
  have guardSpec := AddressGuard.populate_spec base (by simpa only [packed] using aligned)
    (by simpa only [packed] using lower) (by simpa only [packed] using upper)
  have off (i : Fin 25) : Word.toNat (#v[((8 * i.val : ℕ) : ZMod p), 0, 0, 0]) = 8 * i.val := by
    calc
      _ = (((8 * i.val : ℕ) : ZMod p)).val := by simp [Word.toNat_def]
      _ = _ := ZMod.val_natCast_of_lt (by omega)
  have smallWord (i : Fin 25) : Word.isU64 (#v[((8 * i.val : ℕ) : ZMod p), 0, 0, 0]) := by
    apply Word.isU64_of_cases
    · exact lt_of_eq_of_lt (ZMod.val_natCast_of_lt (show 8 * i.val < p by omega)) (by omega)
    all_goals simp
  constructor
  · intro i
    simp only [populateWords, readInput, writeInput, addressInput, AddressGuard.populate, Readers.MemoryAccess.Assumptions, SP1Clean.AddrAddOperation.Assumptions,
      Fin.getElem_fin, Vector.getElem_ofFn, TraceGen.memoryAccessCols_prev_value]
    exact ⟨⟨Address.isU64_asWord base, smallWord i, (by simp)⟩,
      ⟨(by simp), fun _ => TraceGen.wordOfNat_isU64 _, (by rw [shifted]; exact discipline _ (by omega))⟩,
      (by simp), fun _ => TraceGen.wordOfNat_isU64 _, discipline _ window⟩
  · refine ⟨guardSpec, fun i => ?_⟩
    simp only [populateWords, readInput, writeInput, addressInput, AddressGuard.populate, Fin.getElem_fin, Vector.getElem_ofFn]
    refine ⟨SP1Clean.AddrAddOperation.spec_of_sum _ _ _ (Address.bounded_ofNat _) ?_, ?_, ?_⟩
    · rw [Address.toNat_asWord, off, packed, Address.toNat_ofNat _ (by omega)]
    · have read := TraceGen.memoryAccess_spec_of_window (p := p)
        (addr0 := (Address.ofNat (p := p) (ptr + 8 * i.val))[0])
        (addr1 := (Address.ofNat (p := p) (ptr + 8 * i.val))[1])
        (addr2 := (Address.ofNat (p := p) (ptr + 8 * i.val))[2]) (is_real := 1)
        (new_value := TraceGen.wordOfNat (laneWord initial i))
        (value := laneWord initial i) (clk := clk - 1) (prevTs := previous i)
        (by omega) (by omega) (by rw [count]; exact earlier i)
      rw [count, predHigh, ← shifted] at read
      exact read
    · exact TraceGen.memoryAccess_spec_of_window (by omega) clock (by omega)

/-- The integer Keccak ledger of a group of active controllers and arbitrary physical rounds. -/
@[expose] def RoundLedger (calls : Multiset (Inputs (ZMod p))) (rows : Multiset (Permute.Inputs (ZMod p))) : Prop :=
  let live := rows.filter (fun r => r.isReal = 1)
  calls.map startMsg + live.map Permute.outgoing = calls.map stopMsg + live.map Permute.incoming

/-- Even when controllers and rounds arrive out of order, the keyed outputs are exactly the
permutations of the keyed RAM inputs, with their multiplicities. -/
theorem decoded_ledger {calls : Multiset (Inputs (ZMod p))} {rows : Multiset (Permute.Inputs (ZMod p))}
    (valid : ∀ r ∈ rows, Permute.Spec r) (balance : RoundLedger calls rows) :
    calls.map (fun c => (c.clkHigh, c.clkLow, c.stateAddr.addr,
      Semantics.Keccak.permute (Permute.decodeState (startMsg c).state))) =
    calls.map (fun c => (c.clkHigh, c.clkLow, c.stateAddr.addr, Permute.decodeState (stopMsg c).state)) := by
  have eq := Permute.terminal_balance (calls.map startMsg) (calls.map stopMsg)
    (rows.filter (fun r => r.isReal = 1)) (fun r mem =>
      ⟨valid r (Multiset.mem_filter.mp mem).1, (Multiset.mem_filter.mp mem).2⟩) balance
  simpa only [Multiset.map_map, Function.comp_def, startMsg, stopMsg, Permute.terminal_zero,
    Permute.terminal_twentyFour, Semantics.Keccak.permute_eq] using eq

/-- The controller built from guest memory and its 24 generated rows satisfy the local contracts
and pay the controller's actual two endpoint messages. -/
theorem populate_complete (memory : Semantics.ByteMemory) (ptr clk : ℕ) (previous : Fin 25 → ℕ)
    (aligned : ptr % 8 = 0) (lower : 2 ^ 16 ≤ ptr) (upper : ptr + 200 < 2 ^ 48)
    (phase : clk % 8 = 1) (clock : clk < 2 ^ 48) (earlier : ∀ i, previous i < clk) :
    let row := populate (p := p) memory ptr clk previous
    let initial := Semantics.Keccak.input memory ptr
    let rows : Multiset _ := ↑(List.ofFn (Permute.chain initial row.clkHigh row.clkLow row.stateAddr.addr))
    Assumptions row ∧ Spec row ∧ (∀ r ∈ rows, Permute.Spec r) ∧ RoundLedger {row} rows := by
  let initial := Semantics.Keccak.input memory ptr
  let row := populate (p := p) memory ptr clk previous
  obtain ⟨a, s⟩ := populateWords_contract (p := p) initial (Semantics.Keccak.permute initial) ptr clk previous
    aligned lower upper phase clock earlier
  have ends := populateWords_endpoints (p := p) initial (Semantics.Keccak.permute initial) ptr clk previous
  have tab := Permute.table_complete initial row.clkHigh row.clkLow row.stateAddr.addr
  exact ⟨a, s, tab.1, by
    change RoundLedger {row} _
    have start : startMsg row = Permute.endpoint row.clkHigh row.clkLow row.stateAddr.addr 0 initial := ends.1
    have stop : stopMsg row = Permute.endpoint row.clkHigh row.clkLow row.stateAddr.addr 24 (Semantics.Keccak.permute initial) := ends.2
    simp only [RoundLedger, Multiset.map_singleton, start, stop]
    exact tab.2⟩

end SP1Clean.Native.Keccak.Controller
