module

public import SP1Clean.Math.StockBasefold
public import SP1Clean.Math.SP1Field
public import SP1Clean.Semantics.Execution.ProgramTable

/-! # The supervisor Core preprocessing commitment

The released prover orders its fixed tables by chip name (Byte, Program, Range), transposes
each table, and packs the concatenated columns before Reed–Solomon encoding. Program rows
use the same decoder and payload as the native Clean Program channel. All preprocessing is
determined before any execution or shard witness exists.
-/

@[expose] public section

open Clean

namespace SP1Clean.FormalModel.StockPreprocessing

open Semantics StockBasefold Circuit

/-- Physical Program rows before the released block padding. -/
def programRows (image : ProgramImage) : Array (Vector F 16) :=
  ((image.programRows (p := SP1Prime)).map toElements).toArray

/-- A checked executable contributes one physical Program row for each loaded ROM word. -/
theorem programRows_size (image : ProgramImage) (valid : image.Decodable) :
    (programRows image).size = image.rom.length := by
  simpa [programRows] using image.programRows_length (p := SP1Prime) valid

/-- Stock unshaped Program rounds to a multiple of 32, with a 16-row minimum. -/
def programHeight (instructions : Nat) : Nat :=
  max 16 (32 * ((instructions + 31) / 32))

/-- The first seven columns of the released Byte receiver. -/
def byteRow (index : Fin 65536) : Vector F 7 :=
  let b := index.val / 256
  let c := index.val % 256
  #v[(b : F), (c : F), ((b &&& c : Nat) : F), ((b ||| c : Nat) : F),
     ((b ^^^ c : Nat) : F), if b < c then 1 else 0, ((b / 128 : Nat) : F)]

/-- Row zero is a second (0,0). Each positive index has the form 2^bits + value. -/
def rangeRow (index : Fin 131072) : Vector F 2 :=
  let bits := index.val.log2
  #v[((index.val - 2 ^ bits : Nat) : F), (bits : F)]

/-- Read a Program row. Its padding repeats the full first instruction and its PC. -/
def programRow (rows : Array (Vector F 16)) (i : Nat) : Vector F 16 :=
  rows[i]?.getD (rows[0]?.getD (Vector.replicate 16 0))

/-- Flatten each table by columns. These are the coefficients packed into the stacked PCS. -/
def tableColumns {width : Nat} (height : Nat) (row : Fin height → Vector F width) : Array F :=
  (Array.ofFn fun j : Fin width => Array.ofFn fun i : Fin height => (row i)[j]).flatten

theorem tableColumns_size {width : Nat} (height : Nat) (row : Fin height → Vector F width) :
    (tableColumns height row).size = width * height := by
  have constant : (Array.ofFn fun _ : Fin width => height) = Array.replicate width height := by
    ext i <;> simp
  simpa [tableColumns, Array.map_ofFn, Function.comp_def] using congrArg Array.sum constant

/-- Exact ordered coefficients before the stacked PCS appends its zero suffix. -/
def coefficients (rows : Array (Vector F 16)) : Array F :=
  tableColumns 65536 byteRow ++
    tableColumns (programHeight rows.size) (fun i => programRow rows i.val) ++
    tableColumns 131072 rangeRow

/-- Logical coefficient count, including Program block padding. -/
def area (instructions : Nat) : Nat :=
  65536 * 7 + programHeight instructions * 16 + 131072 * 2

theorem coefficients_size (rows : Array (Vector F 16)) : (coefficients rows).size = area rows.size := by
  simp [coefficients, area, tableColumns_size, Nat.mul_comm, Nat.add_assoc]

/-- The PCS extends its last column to the stacking height. -/
def padding (instructions : Nat) : Nat :=
  (2^21 - area instructions % 2^21) % 2^21

/-- Jagged authenticates five shapes: the three fixed tables, a zero-width full-height
dummy, and the remaining zero suffix. The stack height is below the maximum table height. -/
def shapeDigest (instructions : Nat) : Digest :=
  hash #[5,65536,(programHeight instructions : F),131072,2^22,(padding instructions : F),7,16,2,0,1]

/-- Pack the released coefficient stream into columns of height 2^21. The NTT supplies
zeros for the unused tail of the last column and for the fourfold encoding domain. -/
def stackedColumns (rows : Array (Vector F 16)) : Array (Array F) :=
  let data := coefficients rows
  let height := 2^21
  Array.ofFn fun j : Fin ((data.size + height - 1) / height) =>
    data.extract (j.val * height) ((j.val + 1) * height)

/-- Complete released supervisor commitment, determined entirely by the loaded program.
The domain is the release's 2^21 stacking height times its fourfold blowup. -/
def commitment (image : ProgramImage) : Digest :=
  let rows := programRows image
  let domain := CompPoly.CPolynomial.NTT.KoalaBear.domainOfLogN 23 (by decide)
  compress (commit domain (stackedColumns rows)) (shapeDigest rows.size)

/-- Changing only allocated data can affect the septic setup sum but preserves the
commitment to Byte, Program and Range. -/
theorem commitment_eq_of_rom {a b : ProgramImage} (same : a.rom = b.rom) :
    commitment a = commitment b := by
  simp only [commitment, programRows, ProgramImage.programRows, same]

end SP1Clean.FormalModel.StockPreprocessing
