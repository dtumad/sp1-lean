module

public import SP1Clean.Semantics.Execution.Elf
public import SP1Clean.Semantics.Execution.LoadedWords

/-! # The ELF word map at supervisor boot

Program setup reads the loaded bytes while execution installs the decoded instruction
ROM over them. Every instruction byte of a checked ELF has a matching allocation.
-/

@[expose] public section

namespace SP1Clean.Semantics.Elf

private theorem rom_byte_allocated {file : ByteArray} {entry : Nat} {loads : List Segment}
    (valid : (programImage file entry loads).Valid) {row}
    (member : row ∈ (programImage file entry loads).rom) (j : Fin 4) :
    ∃ byte ∈ (programImage file entry loads).image, byte.1.toNat = row.1.toNat + j := by
  obtain ⟨s,load,i,code,rfl⟩ := (mem_rom_iff ..).mp member
  have count : s.codeWords ≤ s.chunks := by unfold Segment.codeWords; split <;> omega
  have bound := (valid.2.1 _ member).2.1.2
  let n := s.address + 4 * i
  change (BitVec.ofNat 64 n).toNat + 4 ≤ 2^48 at bound
  have allocated : 4 * i + j < 4 * s.chunks := by omega
  refine ⟨_, (mem_image_iff ..).mpr ⟨s,load,4 * i + j,allocated,rfl⟩,?_⟩
  change (s.address + (4 * i + j)) % 2^64 = n % 2^64 + j
  change n % 2^64 + 4 ≤ 2^48 at bound
  rw [← Nat.add_assoc, Nat.add_mod]
  change (n % 2^64 + j.val % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : j.val < 2^64), Nat.mod_eq_of_lt (by omega)]

/-- At every address, including gaps and padded segments, the file's loaded bytes
agree with the native boot memory after installing the instruction ROM. -/
theorem supervisor_memory_read {file : ByteArray} {image : ProgramImage}
    (loaded : supervisor? file = some image) (address : Nat) :
    image.initialMemory.read address = image.loadedBytes.read address := by
  obtain ⟨p,parsed,_,rfl⟩ := (supervisor?_eq_some_iff ..).mp loaded
  obtain ⟨entry,headers,_,_,imageEq,_,valid,_⟩ := (load?_eq_some_iff ..).mp parsed
  rw [imageEq] at valid ⊢
  let img := programImage file entry (headers.filter (·.kind == 1))
  change img.initialMemory.read address = img.loadedBytes.read address
  by_cases present : ∃ byte ∈ img.image, byte.1.toNat = address
  · obtain ⟨b,mem,rfl⟩ := present
    rw [img.initialMemory_image valid b mem]
    symm
    apply ByteMemory.read_eq_of_mem
    · exact List.mem_map.mpr ⟨b,mem,rfl⟩
    · intro other listed same
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp listed
      exact congrArg Prod.snd (List.inj_on_of_nodup_map valid.2.2.2.1 hc mem (BitVec.eq_of_toNat_eq same))
  · push Not at present
    rw [img.initialMemory_zero address (fun row mem j h => ?_) present]
    · symm
      apply ByteMemory.read_eq_zero_of_absent
      intro e listed
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp listed
      exact present b mem
    · obtain ⟨b,mem,eq⟩ := rom_byte_allocated valid mem j
      exact present b mem (eq.trans h)

/-- Every word used in setup or as an untouched finalizer has the same value at boot. -/
theorem supervisor_memory_word {file : ByteArray} {image : ProgramImage}
    (loaded : supervisor? file = some image) (address : Nat) :
    image.initialMemory.readWord address = image.loadedBytes.readWord address := by
  unfold ByteMemory.readWord ByteMemory.wordBytes
  simp only [supervisor_memory_read loaded]

end SP1Clean.Semantics.Elf
