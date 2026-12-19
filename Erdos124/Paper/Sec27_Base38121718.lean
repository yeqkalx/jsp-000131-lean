import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 17, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 17, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `435` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·96 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 17, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 96

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (17, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (17, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (17, 2), (18, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (8, 4), (17, 3), (18, 3),
   (3, 8), (3, 9), (12, 4), (8, 5), (3, 10),
   (17, 4), (18, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (17, 5), (3, 13), (18, 5), (8, 7),
   (12, 6), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 530 + 96 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 169, 150, 166, 196, 151, 156, 172, 155, 157, 173, 178,
     180, 224, 158, 174, 204, 159, 175, 205, 182, 212, 228, 183,
     188, 229, 187, 189, 233, 214, 230, 286, 190, 220, 236, 191,
     221, 237, 242, 244, 311, 222, 238, 315, 223, 239, 342, 246,
     512, 318, 247, 252, 319, 251, 253, 370, 372, 386, 350, 254,
     387, 351, 255, 521]
  , [     374, 518, 390, 375, 380, 391, 379, 381, 395, 397, 402, 404,
     382, 403, 398, 383, 527, 399, 425, 406, 422, 452, 407, 412,
     428, 411, 413, 429, 434, 436, 480, 414, 430, 460, 415, 431,
     461, 438, 468, 484, 439, 444, 485, 443, 445, 489, 470, 486,
     574, 446, 476, 492, 447, 477, 493, 498, 500, 606, 478, 494,
     607, 479, 495, 630]
  , [     502, 646, 631, 503, 508, 635, 507, 509, 653, 658, 660, 638,
     510, 654, 639, 511, 655, 681, 662, 678, 708, 663, 668, 684,
     667, 669, 685, 690, 692, 736, 670, 686, 716, 671, 687, 717,
     694, 724, 740, 695, 700, 741, 699, 701, 745, 726, 742, 798,
     702, 732, 748, 703, 733, 749, 754, 756, 823, 734, 750, 827,
     735, 751, 854, 758]
  , [     1120, 830, 759, 764, 831, 763, 765, 882, 884, 898, 862, 766,
     899, 863, 767, 1129, 886, 1126, 902, 887, 892, 903, 891, 893,
     907, 909, 914, 916, 894, 915, 910, 895, 1135, 911, 937, 918,
     934, 964, 919, 924, 940, 923, 925, 941, 946, 948, 992, 926,
     942, 972, 927, 943, 973, 950, 980, 996, 951, 956, 997, 955,
     957, 1001, 982, 998]
  , [     1248, 958, 988, 1004, 959, 989, 1005, 1010, 1012, 1252, 990, 1006,
     1253, 991, 1007, 1257, 1014, 1254, 1310, 1015, 1020, 1260, 1019, 1021,
     1261, 1266, 1268, 1335, 1022, 1262, 1339, 1023, 1263, 1366, 1270, 1536,
     1342, 1271, 1276, 1343, 1275, 1277, 1394, 1396, 1410, 1374, 1278, 1411,
     1375, 1279, 1545, 1398, 1542, 1414, 1399, 1404, 1415, 1403, 1405, 1419,
     1421, 1426, 1428, 1406]
  , [     1427, 1422, 1407, 1551, 1423, 1449, 1430, 1446, 1476, 1431, 1436, 1452,
     1435, 1437, 1453, 1458, 1460, 1504, 1438, 1454, 1484, 1439, 1455, 1485,
     1462, 1492, 1508, 1463, 1468, 1509, 1467, 1469, 1513, 1494, 1510, 1598,
     1470, 1500, 1516, 1471, 1501, 1517, 1522, 1524, 1630, 1502, 1518, 1631,
     1503, 1519, 1654, 1526, 1670, 1655, 1527, 1532, 1659, 1531, 1533, 1677,
     1682, 1684, 1662, 1534]
  , [     1678, 1663, 1535, 1679, 1705, 1686, 1702, 1732, 1687, 1692, 1708, 1691,
     1693, 1709, 1714, 1716, 1760, 1694, 1710, 1740, 1695, 1711, 1741, 1718,
     1748, 1764, 1719, 1724, 1765, 1723, 1725, 1769, 1750, 1766, 1822, 1726,
     1756, 1772, 1727, 1757, 1773, 1778, 1780, 1847, 1758, 1774, 1851, 1759,
     1775, 1878, 1782]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 435,
    maskSum lsU (getMask i) = i + 96 := by decide

theorem M_ok : ∀ i ∈ Finset.range 435,
    maskSum lsU (getMask i) = i + 96 := by
  intro i hi
  have hi' : i < 435 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 96 ≤ n → n ≤ 530 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 96), ?_⟩
  have h := M_ok (n - 96) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 96 ≤ n → n + 96 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 96 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 96 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (96 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121718
