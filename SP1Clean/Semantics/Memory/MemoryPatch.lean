module

public import SP1Clean.Semantics.Memory.MemoryFinalCheck

/-! # Sparse openings of a complete memory boundary

An opening writes whole tagged locations over the known source snapshot. Every in-window
word absent from the opening retains its source value. The canonical opening has one
entry per changed location, regardless of the sparse byte history of either endpoint.
-/

@[expose] public section

namespace SP1Clean.Semantics.MemorySnapshot

/-- Little-endian bytes of a complete word to install. -/
def wordBytes (word : BitVec 64) : Vector (BitVec 8) 8 :=
  Vector.ofFn fun i => word.extractLsb' (8 * i.val) 8

/-- Decoding the eight little-endian bytes of a word recovers the original word. -/
theorem wordBytes_roundtrip (word : BitVec 64) : Word.bytesValue (wordBytes word) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin 8 := ⟨n / 8, by omega⟩
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (n % 8)) (Word.bytesValue_extract (wordBytes word) i)
  have small : n % 8 < 8 := Nat.mod_lt _ (by decide)
  simpa only [wordBytes, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb',
    small, decide_true, Bool.true_and, show 8 * i.val + n % 8 = n by dsimp [i]; omega] using h

/-- Replace exactly one GPR or aligned RAM word. RAM address zero and x0 are distinct. -/
def setWord (s : MemorySnapshot) (key : MemLoc) (word : BitVec 64) : MemorySnapshot :=
  match key with
  | .reg i => {s with registers := s.registers.set i.toNat word i.isLt}
  | .ram cell => {s with memory := s.memory.writeBytes (cell.toNat * 8) (wordBytes word).toList}

theorem read_setWord (s : MemorySnapshot) (key query : MemLoc) (word : BitVec 64) :
    (s.setWord key word).read query = if key = query then word else s.read query := by
  cases key with
  | reg i =>
    cases query with
    | ram _ => rfl
    | reg j =>
      by_cases eq : i = j
      · subst j
        simp [setWord, read]
      · have ne : i.toNat ≠ j.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
        simp [setWord, read, eq, ne]
  | ram i =>
    cases query with
    | reg _ => rfl
    | ram j =>
      by_cases eq : i = j
      · subst j
        simp only [ite_true, setWord, read, ByteMemory.readWord]
        conv_rhs => rw [← wordBytes_roundtrip word]
        congr 1
        apply Vector.ext
        intro n hn
        simp only [ByteMemory.wordBytes, Vector.getElem_ofFn]
        rw [ByteMemory.read_writeBytes_inside _ _ _ n (by simpa using hn)]
        rfl
      · have ne : i.toNat ≠ j.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
        simp only [MemLoc.ram.injEq, eq, ↓reduceIte, setWord, read, ByteMemory.readWord]
        apply congrArg Word.bytesValue
        apply Vector.ext
        intro n hn
        simp only [ByteMemory.wordBytes, Vector.getElem_ofFn]
        apply ByteMemory.read_writeBytes_of_outside
        simp only [Vector.length_toList]
        omega

/-- Reconstruct an endpoint from a sparse opening. Earlier entries take precedence. -/
def applyPatch (source : MemorySnapshot) (entries : List (MemLoc × BitVec 64)) : MemorySnapshot :=
  entries.foldr (fun entry s => s.setWord entry.1 entry.2) source

theorem read_applyPatch (s : MemorySnapshot) (entries : List (MemLoc × BitVec 64)) (key : MemLoc) :
    (s.applyPatch entries).read key =
      (((entries.filter (fun e => decide (e.1 = key))).head?).map Prod.snd).getD (s.read key) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    by_cases eq : e.1 = key
    · simp [applyPatch, read_setWord, eq]
    · simpa [applyPatch, read_setWord, eq] using ih

/-- The shortest opening that includes exactly the native changes. -/
def patch (s t : MemorySnapshot) : List (MemLoc × BitVec 64) :=
  (s.changes t).map fun k => (k, t.read k)

theorem patch_keys (s t : MemorySnapshot) : (s.patch t).map Prod.fst = s.changes t := by
  simp [patch, List.map_map, Function.comp_def]

theorem checkFinal_patch (s t : MemorySnapshot) : s.checkFinal t (s.patch t) = true := by
  apply (checkFinal_iff_changes ..).mpr
  refine ⟨?_, (patch_keys s t).symm ▸ List.Subset.refl _⟩
  rintro _ h
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- A checked opening recovers all in-window words, including untouched low RAM. -/
theorem read_applyPatch_of_checkFinal {s t : MemorySnapshot} {entries}
    (checked : s.checkFinal t entries = true) (key : MemLoc) (bound : key.busAddress < 2 ^ 48) :
    (s.applyPatch entries).read key = t.read key :=
  (read_applyPatch ..).trans (read_of_checkFinal checked key bound)

/-- Word agreement recovers all registers and every byte of the 48-bit address window. -/
theorem equivalent_of_reads {s t : MemorySnapshot}
    (agree : ∀ key : MemLoc, key.busAddress < 2 ^ 48 → s.read key = t.read key) : s.Equivalent t := by
  constructor
  · apply Vector.ext
    intro i hi
    have eq := agree (.reg (BitVec.ofNat 5 i)) (by
      simp only [MemLoc.busAddress, BitVec.toNat_ofNat]
      omega)
    simpa only [read, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] using eq
  · intro addr bound
    let cell := BitVec.ofNat 61 (addr / 8)
    have val : cell.toNat = addr / 8 := Nat.mod_eq_of_lt (by omega)
    have eq := agree (.ram cell) (by simp only [MemLoc.busAddress, val]; omega)
    let i : Fin 8 := ⟨addr % 8, Nat.mod_lt _ (by decide)⟩
    have lane := congrArg (fun w : BitVec 64 => w.extractLsb' (8 * i.val) 8) eq
    simp only [read, val, ByteMemory.readWord_byte _ _ i] at lane
    rwa [show addr / 8 * 8 + i.val = addr by dsimp [i]; omega] at lane

/-- A checked sparse opening reconstructs the complete endpoint up to native observation. -/
theorem applyPatch_equivalent {s t : MemorySnapshot} {entries}
    (checked : s.checkFinal t entries = true) : (s.applyPatch entries).Equivalent t :=
  equivalent_of_reads (read_applyPatch_of_checkFinal checked)

theorem patch_roundtrip (s t : MemorySnapshot) : (s.applyPatch (s.patch t)).Equivalent t :=
  applyPatch_equivalent (checkFinal_patch s t)

/-- Reserve a public number of slots for outgoing register and RAM words. -/
def openPatch? (s t : MemorySnapshot) (capacity : Nat) :
    Option (Vector (Option (MemLoc × BitVec 64)) capacity) :=
  let entries := s.patch t
  if room : entries.length ≤ capacity then
    let data := entries.map some ++ List.replicate (capacity - entries.length) none
    some ⟨data.toArray, by simp [data, Nat.add_sub_of_le room]⟩
  else none

theorem openPatch?_isSome (s t : MemorySnapshot) (capacity : Nat) :
    (s.openPatch? t capacity).isSome = true ↔ (s.changes t).length ≤ capacity := by
  simp [openPatch?, patch]

theorem openPatch?_entries {s t : MemorySnapshot} {capacity : Nat} {slots}
    (opened : s.openPatch? t capacity = some slots) :
    slots.toList.filterMap id = s.patch t := by
  dsimp only [openPatch?] at opened
  split at opened
  · cases Option.some.inj opened
    simp [List.filterMap_map]
  · contradiction

/-- Check the private opening independently of a claimed target. Every listed location
must occur once, fall in the native window and carry a value different from its source. -/
def minimalPatch (s : MemorySnapshot) (entries : List (MemLoc × BitVec 64)) : Bool :=
  decide (entries.map Prod.fst).Nodup &&
    entries.all (fun e => decide (e.1.busAddress < 2 ^ 48 ∧ s.read e.1 ≠ e.2))

theorem minimalPatch_patch (s t : MemorySnapshot) : s.minimalPatch (s.patch t) = true := by
  simp only [minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, patch_keys]
  refine ⟨changes_nodup s t, ?_⟩
  intro e h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact (mem_changes_iff s t k).mp hk

/-- Even for an arbitrary accepted private opening, its keys are exactly the native
changes of its reconstructed target. No independently supplied target is needed. -/
theorem keys_perm_changes {s : MemorySnapshot} {entries : List (MemLoc × BitVec 64)}
    (minimal : s.minimalPatch entries = true) :
    (entries.map Prod.fst).Perm (s.changes (s.applyPatch entries)) := by
  simp only [minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at minimal
  have checked := (checkFinal_iff_reads s (s.applyPatch entries) entries minimal.1
    (fun e h => (minimal.2 e h).1)).mpr (fun k _ => (read_applyPatch s entries k).symm)
  obtain ⟨values, cover⟩ := (checkFinal_iff_changes ..).mp checked
  apply (List.perm_ext_iff_of_nodup minimal.1 (changes_nodup ..)).mpr
  intro k
  refine ⟨?_, fun h => cover h⟩
  intro h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  rw [mem_changes_iff, values e he]
  exact minimal.2 e he

end SP1Clean.Semantics.MemorySnapshot
