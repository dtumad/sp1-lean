module

public import ArkLib.Data.Hash.Poseidon2

/-! # SP1's width-16 Poseidon2 over KoalaBear

The released `slop-koala-bear` constructor reads four external rounds, takes the first
coordinate of each of twenty rows for the partial rounds, then reads four external rounds.
ArkLib supplies the external layer and both round functions. SP1's internal diffusion
acts on Montgomery representatives and contributes a scalar inverse of 2³² when expressed
in canonical field coordinates.
-/

namespace SP1Clean.StockPoseidon2

open Poseidon2

@[expose] public section

/-- Initial four full-round constant vectors from the released `RC16` table. -/
def initial : Vector (Vector KoalaBear.Field 16) 4 := #v[
  #v[2128964168, 288780357, 316938561, 2126233899, 426817493, 1714118888, 1045008582, 1738510837, 889721787, 8866516, 681576474, 419059826, 1596305521, 1583176088, 1584387047, 1529751136],
  #v[1863858111, 1072044075, 517831365, 1464274176, 1138001621, 428001039, 245709561, 1641420379, 1365482496, 770454828, 693167409, 757905735, 136670447, 436275702, 525466355, 1559174242],
  #v[1030087950, 869864998, 322787870, 267688717, 948964561, 740478015, 679816114, 113662466, 2066544572, 1744924186, 367094720, 1380455578, 1842483872, 416711434, 1342291586, 1692058446],
  #v[1493348999, 1113949088, 210900530, 1071655077, 610242121, 1136339326, 2020858841, 1019840479, 678147278, 1678413261, 1361743414, 61132629, 1209546658, 64412292, 1936878279, 1980661727]]

/-- First coordinate of each released internal-round constant row. -/
def partialConstants : Vector KoalaBear.Field 20 := #v[1423960925, 2101391318, 1915532054, 275400051, 1168624859, 1141248885, 356546469, 1165250474, 1320543726, 932505663, 1204226364, 1452576828, 1774936729, 926808140, 1184948056, 1186493834, 843181003, 185193011, 452207447, 510054082]

/-- Terminal four full-round constant vectors. -/
def terminal : Vector (Vector KoalaBear.Field 16) 4 := #v[
  #v[1139268644, 630873441, 669538875, 462500858, 876500520, 1214043330, 383937013, 375087302, 636912601, 307200505, 390279673, 1999916485, 1518476730, 1606686591, 1410677749, 1581191572],
  #v[1004269969, 143426723, 1747283099, 1016118214, 1749423722, 66331533, 1177761275, 1581069649, 1851371119, 852520128, 1499632627, 1820847538, 150757557, 884787840, 619710451, 1651711087],
  #v[505263814, 212076987, 1482432120, 1458130652, 382871348, 417404007, 2066495280, 1996518884, 902934924, 582892981, 1337064375, 1199354861, 2102596038, 1533193853, 1436311464, 2012303432],
  #v[839997195, 1225781098, 2011967775, 575084315, 1309329169, 786393545, 995788880, 1702925345, 1444525226, 908073383, 1811535085, 1531002367, 1635653662, 1585100155, 867006515, 879151050]]

/-- SP1's power-of-two internal diagonal and released scalar constants. -/
def parameters : Params := { params16 with
  internalDiagVectors := #v[-2, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 32768]
  roundConstants := (initial.flatten ++ partialConstants ++ terminal.flatten)
}

/-- The released program-setup permutation, expressed using ArkLib's round functions. -/
def permute (input : Vector KoalaBear.Field 16) : Vector KoalaBear.Field 16 :=
  let state := initial.foldl (fullRound parameters) (externalLinearLayer parameters input)
  let scale : KoalaBear.Field := (2^32)⁻¹
  let state := partialConstants.foldl (fun s k => (partialRound parameters s k).map (· * scale)) state
  terminal.foldl (fullRound parameters) state

end

/-
The public permutation above uses ArkLib's round definitions. For native code, specialize
the field operations to the underlying Fin arithmetic and combine adjacent vector traversals.
This matters for the 2^23-leaf supervisor key. The compiler rule below checks the replacement
against the original function, including the scaling after every partial round.
-/
namespace Compiled

private abbrev K := KoalaBear.Field
private abbrev State := Vector K 16

@[inline] private def add (x y : K) : K := Fin.add (n := KoalaBear.fieldSize) x y
@[inline] private def mul (x y : K) : K := Fin.mul (n := KoalaBear.fieldSize) x y
@[inline] private def cube (x : K) : K := mul (mul x x) x

private def block (v : Vector K 4) : Vector K 4 :=
  letI : Add K := ⟨add⟩
  letI : Mul K := ⟨mul⟩
  Vector.Matrix.mulVec m4Matrix v

private def externalLayer (v : State) : State :=
  let rows := (Vector.Matrix.ofFlatten (m := 4) (n := 4) v).map block
  let sums := (Vector.Matrix.transpose rows).map (fun col => col.foldl add 0)
  (rows.map (fun row => row.zipWith add sums)).flatten

private def full (v c : State) : State :=
  externalLayer (v.zipWith (fun x k => cube (add x k)) c)

-- A local let here is inlined into the loop, computing the same inverse for each lane.
private def scale : K := (2^32)⁻¹

private def step (v : State) (c : K) : State :=
  let v := v.set 0 (cube (add v[0] c))
  let sum := v.foldl add 0
  v.zipWith (fun x d => mul (add sum (mul d x)) scale) parameters.internalDiagVectors

/-- Executable specialization of the stock width-16 permutation. -/
public def run (input : Vector KoalaBear.Field 16) : Vector KoalaBear.Field 16 :=
  let state := initial.foldl full (externalLayer input)
  let state := partialConstants.foldl step state
  terminal.foldl full state

private theorem cube_eq (x : K) : x ^ sBoxDegree = cube x := by
  change x ^ (3 : Nat) = x * x * x
  rw [pow_succ, sq]

private theorem full_eq : fullRound parameters = full := by
  funext v c
  simp only [fullRound, Vector.map_zipWith, cube_eq]
  rfl

private theorem step_eq :
    (fun v c => (partialRound parameters v c).map (· * (2^32 : KoalaBear.Field)⁻¹)) = step := by
  funext v c
  simp only [partialRound, Vector.getElem_set_self, Vector.set_set, cube_eq,
    internalLinearLayer, Vector.map_zipWith]
  rfl

/-- The compiled permutation agrees with the released round sequence on every input. -/
@[csimp] public theorem permute_eq_run : SP1Clean.StockPoseidon2.permute = run := by
  funext v
  simp only [SP1Clean.StockPoseidon2.permute, full_eq, step_eq]
  rfl

end Compiled

end SP1Clean.StockPoseidon2
