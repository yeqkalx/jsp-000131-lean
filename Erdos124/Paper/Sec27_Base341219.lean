import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `457` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341219

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4), (19, 2), (3, 6), (4, 5),
   (12, 3), (3, 7), (4, 6), (3, 8), (19, 3),
   (4, 7), (3, 9), (12, 4), (3, 10), (4, 8),
   (19, 4), (3, 11), (12, 5), (4, 9), (3, 12),
   (4, 10), (3, 13), (19, 5), (12, 6), (4, 11),
   (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 539 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     124, 146, 140, 125, 126, 141, 142, 127, 192, 143, 150, 193,
     153, 151, 263, 169, 155, 196, 156, 171, 178, 157, 158, 179,
     173, 159, 271, 203, 175, 182, 225, 185, 183, 206, 227, 187,
     207, 188, 285, 217, 189, 190, 233, 219, 191, 220, 235, 242,
     221, 222, 243, 237, 223, 335, 316, 239, 246, 317, 249, 247,
     347, 319, 251, 363]
  , [     252, 349, 350, 253, 254, 351, 516, 255, 367, 374, 389, 377,
     375, 393, 391, 379, 523, 380, 402, 396, 381, 382, 397, 398,
     383, 448, 399, 406, 449, 409, 407, 553, 425, 411, 452, 412,
     427, 434, 413, 414, 435, 429, 415, 587, 459, 431, 438, 481,
     441, 439, 462, 483, 443, 463, 444, 601, 473, 445, 446, 489,
     475, 447, 476, 491]
  , [     498, 477, 478, 499, 493, 479, 644, 623, 495, 502, 633, 505,
     503, 647, 635, 507, 636, 508, 652, 637, 509, 510, 654, 639,
     511, 655, 662, 705, 665, 663, 775, 681, 667, 708, 668, 683,
     690, 669, 670, 691, 685, 671, 783, 715, 687, 694, 737, 697,
     695, 718, 739, 699, 719, 700, 797, 729, 701, 702, 745, 731,
     703, 732, 747, 754]
  , [     733, 734, 755, 749, 735, 847, 828, 751, 758, 829, 761, 759,
     859, 831, 763, 875, 764, 861, 862, 765, 766, 863, 1083, 767,
     879, 886, 901, 889, 887, 905, 903, 891, 1116, 892, 914, 908,
     893, 894, 909, 910, 895, 960, 911, 918, 961, 921, 919, 1161,
     937, 923, 964, 924, 939, 946, 925, 926, 947, 941, 927, 1216,
     971, 943, 950, 993]
  , [     953, 951, 974, 995, 955, 975, 956, 1202, 985, 957, 958, 1001,
     987, 959, 988, 1003, 1010, 989, 990, 1011, 1005, 991, 1211, 1231,
     1007, 1014, 1241, 1017, 1015, 1257, 1243, 1019, 1244, 1020, 1266, 1245,
     1021, 1022, 1261, 1247, 1023, 1340, 1263, 1270, 1341, 1273, 1271, 1371,
     1343, 1275, 1387, 1276, 1373, 1374, 1277, 1278, 1375, 1540, 1279, 1391,
     1398, 1413, 1401, 1399]
  , [     1417, 1415, 1403, 1547, 1404, 1426, 1420, 1405, 1406, 1421, 1422, 1407,
     1472, 1423, 1430, 1473, 1433, 1431, 1577, 1449, 1435, 1476, 1436, 1451,
     1458, 1437, 1438, 1459, 1453, 1439, 1611, 1483, 1455, 1462, 1505, 1465,
     1463, 1486, 1507, 1467, 1487, 1468, 1625, 1497, 1469, 1470, 1513, 1499,
     1471, 1500, 1515, 1522, 1501, 1502, 1523, 1517, 1503, 1668, 1647, 1519,
     1526, 1657, 1529, 1527]
  , [     1671, 1659, 1531, 1660, 1532, 1676, 1661, 1533, 1534, 1678, 1663, 1535,
     1679, 1686, 1729, 1689, 1687, 1799, 1705, 1691, 1732, 1692, 1707, 1714,
     1693, 1694, 1715, 1709, 1695, 1807, 1739, 1711, 1718, 1761, 1721, 1719,
     1742, 1763, 1723, 1743, 1724, 1821, 1753, 1725, 1726, 1769, 1755, 1727,
     1756, 1771, 1778, 1757, 1758, 1779, 1773, 1759, 1871, 1852, 1775, 1782,
     1853, 1785, 1783, 1883]
  , [     1855, 1787, 1899, 1788, 1885, 1886, 1789, 1790, 1887]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 457,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 457,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 457 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 539 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341219
