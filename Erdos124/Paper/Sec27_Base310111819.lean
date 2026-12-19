import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 11, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 11, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `391` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·126 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310111819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 11, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 126

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (11, 2),
   (3, 5), (18, 2), (19, 2), (3, 6), (10, 3),
   (11, 3), (3, 7), (18, 3), (3, 8), (19, 3),
   (10, 4), (11, 4), (3, 9), (3, 10), (10, 5),
   (18, 4), (19, 4), (11, 5), (3, 11), (3, 12),
   (10, 6), (3, 13), (11, 6), (18, 5), (19, 5),
   (3, 14), (10, 7), (3, 15)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 16 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 16 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 16 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 16).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 516 + 126 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     208, 178, 180, 158, 174, 181, 159, 175, 517, 210, 212, 182,
     186, 188, 183, 187, 189, 301, 523, 214, 218, 220, 190, 219,
     221, 191, 303, 537, 242, 244, 222, 238, 245, 223, 239, 317,
     539, 541, 246, 250, 252, 247, 251, 253, 319, 565, 543, 370,
     372, 254, 366, 373, 255, 367, 567, 384, 573, 374, 378, 380,
     375, 379, 381, 603]
  , [     386, 388, 392, 387, 382, 393, 606, 383, 629, 400, 390, 394,
     396, 391, 395, 397, 636, 631, 402, 404, 408, 398, 405, 409,
     399, 638, 649, 450, 406, 410, 412, 407, 411, 413, 429, 651,
     464, 434, 436, 414, 430, 437, 415, 431, 665, 466, 468, 438,
     442, 444, 439, 443, 445, 667, 669, 470, 474, 476, 446, 475,
     477, 447, 693, 671]
  , [     498, 500, 478, 494, 501, 479, 495, 695, 699, 701, 502, 506,
     508, 503, 507, 509, 731, 733, 703, 815, 1045, 510, 756, 734,
     511, 757, 735, 751, 829, 1047, 1051, 758, 762, 764, 759, 763,
     765, 831, 1070, 1077, 882, 884, 766, 878, 885, 767, 879, 1084,
     896, 1083, 886, 890, 892, 887, 891, 893, 1086, 898, 900, 904,
     899, 894, 905, 1140]
  , [     895, 1134, 912, 902, 906, 908, 903, 907, 909, 1146, 1148, 914,
     916, 920, 910, 917, 921, 911, 1155, 1150, 962, 918, 922, 924,
     919, 923, 925, 941, 1159, 976, 946, 948, 926, 942, 949, 927,
     943, 1173, 978, 980, 950, 954, 956, 951, 955, 957, 1175, 1179,
     982, 986, 988, 958, 987, 989, 959, 1198, 1205, 1010, 1012, 990,
     1006, 1013, 991, 1007]
  , [     1212, 1207, 1211, 1014, 1018, 1020, 1015, 1019, 1021, 1214, 1243, 1245,
     1215, 1327, 1022, 1266, 1268, 1023, 1262, 1269, 1247, 1263, 1341, 1563,
     1565, 1270, 1274, 1276, 1271, 1275, 1277, 1343, 1589, 1567, 1394, 1396,
     1278, 1390, 1397, 1279, 1391, 1591, 1408, 1597, 1398, 1402, 1404, 1399,
     1403, 1405, 1627, 1410, 1412, 1416, 1411, 1406, 1417, 1630, 1407, 1653,
     1424, 1414, 1418, 1420]
  , [     1415, 1419, 1421, 1660, 1655, 1426, 1428, 1432, 1422, 1429, 1433, 1423,
     1662, 1673, 1474, 1430, 1434, 1436, 1431, 1435, 1437, 1453, 1675, 1488,
     1458, 1460, 1438, 1454, 1461, 1439, 1455, 1689, 1490, 1492, 1462, 1466,
     1468, 1463, 1467, 1469, 1691, 1693, 1494, 1498, 1500, 1470, 1499, 1501,
     1471, 1717, 1695, 1522, 1524, 1502, 1518, 1525, 1503, 1519, 1719, 1723,
     1725, 1526, 1530, 1532]
  , [     1527, 1531, 1533, 1755, 1757, 1727, 1839]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 391,
    maskSum lsU (getMask i) = i + 126 := by decide

theorem M_ok : ∀ i ∈ Finset.range 391,
    maskSum lsU (getMask i) = i + 126 := by
  intro i hi
  have hi' : i < 391 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 126 ≤ n → n ≤ 516 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 126), ?_⟩
  have h := M_ok (n - 126) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 126 ≤ n → n + 126 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 126 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 126 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (126 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310111819
