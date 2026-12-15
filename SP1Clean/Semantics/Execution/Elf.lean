module

public import SP1Clean.Semantics.Execution.ProgramTable
public import Std.Data.TreeMap.Basic

/-! # Load SP1 programs from ELF bytes

The released executor reads little-endian RISC-V ELF32 and ELF64 executables. Trusted
executable segments form a contiguous instruction stream. All loadable segments
initialize memory, including word slots occupied only by BSS. Each segment supplies the
permissions for the pages it overlaps, in program-header order. A SUCCINCT note enables
the untrusted address interval. Profiling and trap symbols are outside the supervisor
boot image.
-/

@[expose] public section

namespace SP1Clean.Semantics.Elf

/-- The header fields consumed by the released segment loader. -/
structure Segment where
  /-- ELF program-header type. -/
  kind : Nat
  /-- Segment permission and execution flags. -/
  flags : Nat
  /-- Byte offset in the ELF file. -/
  offset : Nat
  /-- Virtual address of the first segment byte. -/
  address : Nat
  /-- Number of file-backed bytes. -/
  fileSize : Nat
  /-- Memory extent before rounding to instruction chunks. -/
  memSize : Nat
deriving DecidableEq, Repr

/-- Little-endian unsigned integer in a checked file span. -/
def uint? (file : ByteArray) (offset width : Nat) : Option Nat := do
  guard (offset + width ≤ file.size)
  return (file.extract offset (offset + width)).data.foldr (fun byte high => byte.toNat + 256 * high) 0

/-- Decode one program header at its file offset. -/
def header? (file : ByteArray) (wide : Bool) (p : Nat) : Option Segment := do
  let w := if wide then 8 else 4
  return {
    kind := ← uint? file p 4
    flags := ← uint? file (p + (if wide then 4 else 24)) 4
    offset := ← uint? file (p + (if wide then 8 else 4)) w
    address := ← uint? file (p + (if wide then 16 else 8)) w
    fileSize := ← uint? file (p + (if wide then 32 else 16)) w
    memSize := ← uint? file (p + (if wide then 40 else 20)) w }

/-- File spans of the first ELF symbol table and its linked string table. -/
structure SymbolTable where
  /-- Raw entries of the selected ELF symbol table, in file order. -/
  symbols : ByteArray
  /-- Bytes of the linked string table used to resolve symbol names. -/
  strings : ByteArray

/-- Resolve the same SHT_SYMTAB and linked string table as the released loader. -/
def symbolTable? (file : ByteArray) (wide : Bool) : Option (Option SymbolTable) := do
  let w := if wide then 8 else 4
  let start ← uint? file (24 + 2*w) w
  if start == 0 then return none
  let sizes := if wide then 54 else 42
  let entrySize ← uint? file (sizes + 4) 2
  let count ← uint? file (sizes + 6) 2
  let sizePos := if wide then 32 else 20
  let offsetPos := if wide then 24 else 16
  guard (entrySize == (if wide then 64 else 40))
  let n ← if count == 0 then do
    guard (start + entrySize ≤ file.size)
    uint? file (start + sizePos) w
  else some count
  guard (start + n * entrySize ≤ file.size)
  let some index := (List.range n).find? (fun i => uint? file (start + i * entrySize + 4) 4 == some 2)
    | return none
  let sym := start + index * entrySize
  let linked ← uint? file (sym + (if wide then 40 else 24)) 4
  guard (linked < n)
  guard ((← uint? file (sym + (if wide then 56 else 36)) w) == (if wide then 24 else 16))
  let sectionBytes := fun hdr => do
    let off ← uint? file (hdr + offsetPos) w
    let size ← uint? file (hdr + sizePos) w
    guard (off + size ≤ file.size)
    return file.extract off (off + size)
  return some ⟨← sectionBytes sym, ← sectionBytes (start + linked * entrySize)⟩

/-- First exact, NUL-terminated trap-context symbol. Ignore invalid name offsets and
trailing partial symbol entries as the released symbol iterator does. -/
def SymbolTable.trapContext (table : SymbolTable) (wide : Bool) : Option Nat := Id.run do
  let stride := if wide then 24 else 16
  let name := "__SUCCINCT_TRAP_CONTEXT".toUTF8.push 0
  for i in [:table.symbols.size / stride] do
    let pos := i * stride
    if let some off := uint? table.symbols pos 4 then
      if table.strings.extract off (off + name.size) == name then
        return uint? table.symbols (pos + (if wide then 8 else 4)) (if wide then 8 else 4)
  return none

/-- The key uses the optional trap symbol even on a file without an untrusted heap. -/
def trapContext? (file : ByteArray) : Option (Option Nat) := do
  let cls ← uint? file 4 1
  guard (cls == 1 || cls == 2)
  let wide := cls == 2
  let table ← symbolTable? file wide
  return table.bind (·.trapContext wide)

/-- Decode the entry point and all program headers. Both ELF classes use the same segment
semantics after decoding. -/
def headers? (file : ByteArray) : Option (Nat × List Segment) := do
  guard ((← uint? file 0 4) == 0x464c457f)
  let cls ← uint? file 4 1
  guard (cls == 1 || cls == 2)
  guard ((← uint? file 5 2) == 0x0101)
  guard ((← uint? file 16 4) == 0x00f30002)
  let wide := cls == 2
  let w := if wide then 8 else 4
  guard ((if wide then 64 else 52) ≤ file.size)
  let entry ← uint? file 24 w
  guard (entry < 2^48 - 1 && entry % 4 == 0)
  let ph ← uint? file (24 + w) w
  let sh ← uint? file (24 + 2*w) w
  let sizes := if wide then 54 else 42
  let stride ← uint? file sizes 2
  let count ← uint? file (sizes + 2) 2
  let _ ← symbolTable? file wide
  let n ← if count == 0xffff then do
    guard (sh + (if wide then 64 else 40) ≤ file.size)
    uint? file (sh + (if wide then 44 else 28)) 4
  else some count
  guard (ph != 0 && stride == (if wide then 56 else 32) && n ≤ 256 && ph + n * stride ≤ file.size)
  return (entry, ← (List.range n).mapM (fun i => header? file wide (ph + i * stride)))

/-- Executable words with the stock untrusted-segment flag clear enter the supervisor ROM. -/
def Segment.trusted (s : Segment) : Bool := s.flags.testBit 0 && !s.flags.testBit 20

/-- The loader visits four-byte chunks, including a trailing partial chunk. -/
def Segment.chunks (s : Segment) : Nat := (s.memSize + 3) / 4

/-- Only chunks with at least one file byte contribute instructions. -/
def Segment.codeWords (s : Segment) : Nat :=
  if s.trusted then min s.chunks ((s.fileSize + 3) / 4) else 0

/-- The byte contributed by a visited chunk. File bytes precede the zero-filled suffix. -/
def Segment.byte (s : Segment) (file : ByteArray) (i : Nat) : BitVec 8 :=
  if i < s.fileSize then (file[s.offset + i]?.getD 0).toBitVec else 0

/-- Four little-endian bytes of one executable chunk. -/
def Segment.word (s : Segment) (file : ByteArray) (i : Nat) : BitVec 32 :=
  let b := fun j => (s.byte file (4 * i + j)).toNat
  BitVec.ofNat 32 (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3)))

/-- Executable segment rows and all four-byte allocations in load order. -/
def programImage (file : ByteArray) (entry : Nat) (loads : List Segment) : ProgramImage where
  entry := BitVec.ofNat 64 entry
  rom := loads.flatMap fun s => (List.range s.codeWords).map fun i =>
    (BitVec.ofNat 64 (s.address + 4 * i), s.word file i)
  image := loads.flatMap fun s => (List.range (4 * s.chunks)).map fun i =>
    (BitVec.ofNat 64 (s.address + i), s.byte file i)

theorem mem_rom_iff (file : ByteArray) (entry : Nat) (loads : List Segment) (row) :
    row ∈ (programImage file entry loads).rom ↔ ∃ s ∈ loads, ∃ i < s.codeWords,
      (BitVec.ofNat 64 (s.address + 4 * i), s.word file i) = row := by
  simp [programImage]

theorem mem_image_iff (file : ByteArray) (entry : Nat) (loads : List Segment) (row) :
    row ∈ (programImage file entry loads).image ↔ ∃ s ∈ loads, ∃ i < 4 * s.chunks,
      (BitVec.ofNat 64 (s.address + i), s.byte file i) = row := by
  simp [programImage]

/-- File padding and BSS occupy real addresses even when the stored byte is zero. -/
theorem mem_zero_fill {file : ByteArray} {entry : Nat} {loads : List Segment} {s : Segment}
    (load : s ∈ loads) {i : Nat} (bss : s.fileSize ≤ i) (allocated : i < 4 * s.chunks) :
    (BitVec.ofNat 64 (s.address + i), 0) ∈ (programImage file entry loads).image :=
  (mem_image_iff ..).mpr ⟨s,load,i,allocated,by simp [Segment.byte,Nat.not_lt.mpr bss]⟩

/-- The optional address interval in an SP1 executable's untrusted-program note. -/
abbrev UntrustedRange := Nat × Nat

/-- Scan the bounded records of a note segment for the SP1 heap descriptor. -/
def note? (file : ByteArray) (stop : Nat) : Nat → Nat → Option (Option UntrustedRange)
  | fuel, p => do
    if p ≥ stop then return none
    let fuel + 1 := fuel | none
    guard (p + 12 ≤ stop)
    let nameSize ← uint? file p 4
    let descSize ← uint? file (p + 4) 4
    let kind ← uint? file (p + 8) 4
    let start := p + 12
    let desc := start + ((nameSize + 3) / 4) * 4
    guard (start + nameSize ≤ stop && desc + descSize ≤ stop)
    let bytes := file.extract start (start + nameSize)
    let name ← String.fromUTF8? ⟨(bytes.data.toList.takeWhile (· != 0)).toArray⟩
    if name == "SUCCINCT" && kind == 1 && descSize == 20 && uint? file desc 4 == some 49 then
      let lo ← uint? file (desc + 4) 8
      let hi ← uint? file (desc + 12) 8
      guard (lo < hi)
      return some (lo,hi)
    note? file stop fuel (desc + ((descSize + 3) / 4) * 4)

/-- Per-page masks use the last load touching a page, even when segments share a page. -/
def pageMap (loads : List Segment) : Std.TreeMap (BitVec 36) (BitVec 8) :=
  loads.foldl (fun pages s =>
    let first := s.address / 4096
    let stop := (s.address + s.memSize + 4095) / 4096
    (List.range (stop - first)).foldl (fun m i =>
      m.insert (BitVec.ofNat 36 (first + i)) (BitVec.ofNat 8 s.flags)) pages) ∅

/-- The loaded fields needed for execution and initial-key setup. -/
structure Program where
  /-- Native instruction ROM, entry point and allocated bytes. -/
  image : ProgramImage
  /-- Permissions installed by the ELF's load segments. -/
  pages : Std.TreeMap (BitVec 36) (BitVec 8)
  /-- Optional heap interval from the SUCCINCT note. -/
  untrusted : Option UntrustedRange

/-- Setup includes page masks exactly when the note enables untrusted programs. -/
def Program.protection (p : Program) : Option (Std.TreeMap (BitVec 36) (BitVec 8)) :=
  p.untrusted.map fun _ => p.pages

/-- Check the ordered load segments and return the heap interval from the first SP1 note. -/
def configuration? (file : ByteArray) (headers : List Segment) : Option (Option UntrustedRange) := do
  let mut previousEnd := 0
  let mut base : Option Nat := none
  let mut total := 0
  let mut untrusted := none
  for s in headers do
    if s.kind == 1 then
      let stop := s.address + s.memSize
      guard (0x78000000 ≤ s.address && s.address % 4 == 0 && previousEnd ≤ s.address && stop ≤ 2^48)
      guard (s.fileSize != 2^48 - 1 && s.memSize != 2^48 - 1 && s.address + s.fileSize < 2^64)
      guard (s.flags.testBit 2 && !(s.flags.testBit 0 && s.flags.testBit 1))
      let read := min s.fileSize (4 * s.chunks)
      guard (read == 0 || s.offset + read ≤ file.size)
      if s.trusted then
        let first := base.getD s.address
        guard (s.address == first + 4 * total)
        base := some first
        total := total + s.codeWords
        guard (total ≤ 2^22)
      previousEnd := stop
    if s.kind == 4 && untrusted.isNone then
      let stop := s.offset + s.fileSize
      guard (stop ≤ file.size)
      untrusted ← note? file stop (s.fileSize / 12 + 1) s.offset
  guard (total > 0)
  return untrusted

/-- Parse one executable into the checked native ISA and address domain. -/
def load? (file : ByteArray) : Option Program := do
  let (entry, headers) ← headers? file
  let untrusted ← configuration? file headers
  let loads := headers.filter (·.kind == 1)
  let image := programImage file entry loads
  guard (image.Valid ∧ image.Decodable)
  return ⟨image,pageMap loads,untrusted⟩

/-- Each checked image has the actual file entry, ROM, byte allocations and page map of
its decoded load headers. The same image passes the native validation and decoder. -/
theorem load?_eq_some_iff (file : ByteArray) (p : Program) :
    load? file = some p ↔ ∃ entry headers, headers? file = some (entry,headers) ∧
      configuration? file headers = some p.untrusted ∧
      p.image = programImage file entry (headers.filter (·.kind == 1)) ∧
      p.pages = pageMap (headers.filter (·.kind == 1)) ∧ p.image.Valid ∧ p.image.Decodable := by
  cases p with
  | mk image pages untrusted =>
    unfold load?
    cases hh : headers? file with
    | none => simp
    | some pair =>
      obtain ⟨entry,headers⟩ := pair
      cases hs : configuration? file headers with
      | none => simp [hs]
      | some mode =>
        by_cases h : (programImage file entry (headers.filter (·.kind == 1))).Valid ∧
          (programImage file entry (headers.filter (·.kind == 1))).Decodable
        · simp [hs,h]
          grind
        · simp [hs,h]
          grind

/-- The supervisor profile excludes files that enable untrusted execution. -/
def supervisor? (file : ByteArray) : Option ProgramImage := do
  let p ← load? file
  guard p.untrusted.isNone
  return p.image

theorem supervisor?_eq_some_iff (file : ByteArray) (image : ProgramImage) :
    supervisor? file = some image ↔ ∃ p, load? file = some p ∧ p.untrusted = none ∧ p.image = image := by
  cases h : load? file with
  | none => simp [supervisor?,h]
  | some p => cases hm : p.untrusted <;> simp [supervisor?,h,hm]

end SP1Clean.Semantics.Elf
