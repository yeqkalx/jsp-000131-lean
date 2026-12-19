import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `453` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·87 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341223

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 87

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (23, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (23, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4), (23, 2), (3, 6), (4, 5),
   (12, 3), (3, 7), (4, 6), (3, 8), (23, 3),
   (4, 7), (3, 9), (12, 4), (3, 10), (4, 8),
   (3, 11), (12, 5), (4, 9), (23, 4), (3, 12),
   (4, 10), (3, 13), (12, 6), (4, 11), (3, 14),
   (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 539 + 87 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     124, 141, 142, 125, 126, 143, 150, 127, 153, 151, 263, 195,
     155, 166, 156, 169, 167, 157, 158, 171, 178, 159, 271, 179,
     173, 174, 279, 211, 175, 182, 225, 185, 183, 214, 227, 187,
     215, 188, 287, 219, 189, 190, 233, 231, 191, 222, 235, 242,
     223, 311, 243, 237, 238, 343, 316, 239, 246, 317, 249, 247,
     359, 319, 251, 363]
  , [     252, 351, 516, 253, 254, 366, 389, 255, 367, 374, 391, 377,
     375, 395, 402, 379, 531, 380, 397, 398, 381, 382, 399, 406,
     383, 409, 407, 579, 451, 411, 422, 412, 425, 423, 413, 414,
     427, 434, 415, 563, 435, 429, 430, 595, 467, 431, 438, 481,
     441, 439, 470, 483, 443, 471, 444, 603, 475, 445, 446, 489,
     487, 447, 478, 491]
  , [     498, 479, 627, 499, 493, 494, 646, 623, 495, 502, 633, 505,
     503, 658, 635, 507, 636, 508, 654, 637, 509, 510, 662, 639,
     511, 663, 775, 707, 667, 678, 668, 681, 679, 669, 670, 683,
     690, 671, 783, 691, 685, 686, 791, 723, 687, 694, 737, 697,
     695, 726, 739, 699, 727, 700, 799, 731, 701, 702, 745, 743,
     703, 734, 747, 754]
  , [     735, 823, 755, 749, 750, 855, 828, 751, 758, 829, 761, 759,
     871, 831, 763, 875, 764, 863, 1081, 765, 766, 878, 901, 767,
     879, 886, 903, 889, 887, 907, 914, 891, 1118, 892, 909, 910,
     893, 894, 911, 918, 895, 921, 919, 1142, 963, 923, 934, 924,
     937, 935, 925, 926, 939, 946, 927, 1150, 947, 941, 942, 1177,
     979, 943, 950, 993]
  , [     953, 951, 982, 995, 955, 983, 956, 1202, 987, 957, 958, 1001,
     999, 959, 990, 1003, 1010, 991, 1209, 1011, 1005, 1006, 1211, 1239,
     1007, 1014, 1243, 1017, 1015, 1257, 1255, 1019, 1246, 1020, 1266, 1247,
     1021, 1022, 1261, 1262, 1023, 1340, 1263, 1270, 1341, 1273, 1271, 1383,
     1343, 1275, 1387, 1276, 1375, 1540, 1277, 1278, 1390, 1413, 1279, 1391,
     1398, 1415, 1401, 1399]
  , [     1419, 1426, 1403, 1555, 1404, 1421, 1422, 1405, 1406, 1423, 1430, 1407,
     1433, 1431, 1603, 1475, 1435, 1446, 1436, 1449, 1447, 1437, 1438, 1451,
     1458, 1439, 1587, 1459, 1453, 1454, 1619, 1491, 1455, 1462, 1505, 1465,
     1463, 1494, 1507, 1467, 1495, 1468, 1627, 1499, 1469, 1470, 1513, 1511,
     1471, 1502, 1515, 1522, 1503, 1651, 1523, 1517, 1518, 1670, 1647, 1519,
     1526, 1657, 1529, 1527]
  , [     1682, 1659, 1531, 1660, 1532, 1678, 1661, 1533, 1534, 1686, 1663, 1535,
     1687, 1799, 1731, 1691, 1702, 1692, 1705, 1703, 1693, 1694, 1707, 1714,
     1695, 1807, 1715, 1709, 1710, 1815, 1747, 1711, 1718, 1761, 1721, 1719,
     1750, 1763, 1723, 1751, 1724, 1823, 1755, 1725, 1726, 1769, 1767, 1727,
     1758, 1771, 1778, 1759, 1847, 1779, 1773, 1774, 1879, 1852, 1775, 1782,
     1853, 1785, 1783, 1895]
  , [     1855, 1787, 1899, 1788, 1887]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 453,
    maskSum lsU (getMask i) = i + 87 := by decide

theorem M_ok : ∀ i ∈ Finset.range 453,
    maskSum lsU (getMask i) = i + 87 := by
  intro i hi
  have hi' : i < 453 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 87 ≤ n → n ≤ 539 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 87), ?_⟩
  have h := M_ok (n - 87) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 87 ≤ n → n + 87 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 87 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 87 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (87 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341223
