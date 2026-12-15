module

public import ArkLib.Data.Hash.Poseidon2

/-! # SP1's width-16 Poseidon2 over KoalaBear

The released `slop-koala-bear` constructor reads four external rounds, takes the first
coordinate of each of twenty rows for the partial rounds, then reads four external rounds.
ArkLib supplies the external layer and both round functions. SP1's internal diffusion
acts on Montgomery representatives and contributes a scalar inverse of 2³² when expressed
in canonical field coordinates.
-/

@[expose] public section

namespace SP1Clean.StockPoseidon2

open Poseidon2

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

end SP1Clean.StockPoseidon2
