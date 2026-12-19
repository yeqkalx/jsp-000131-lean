import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 13, 20, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 13, 20, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `499` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·245 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37132024

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 13, 20, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 245

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (20, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (13, 2),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (20, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (13, 2),
   (3, 5), (7, 3), (20, 2), (24, 2), (3, 6),
   (3, 7), (13, 3), (7, 4), (3, 8), (20, 3),
   (24, 3), (7, 5), (3, 9), (13, 4), (3, 10),
   (7, 6), (20, 4), (3, 11), (24, 4), (13, 5),
   (3, 12), (7, 7), (3, 13), (20, 5), (3, 14),
   (13, 6), (7, 8), (24, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 743 + 245 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     575, 1025, 626, 607, 622, 627, 664, 623, 632, 662, 680, 630,
     663, 666, 631, 634, 667, 636, 635, 684, 637, 774, 670, 715,
     638, 671, 686, 639, 779, 687, 696, 738, 719, 694, 739, 787,
     695, 698, 792, 700, 699, 790, 701, 731, 746, 733, 702, 747,
     795, 703, 797, 754, 735, 750, 755, 843, 751, 760, 814, 819,
     758, 815, 824, 759]
  , [     762, 822, 764, 763, 823, 765, 902, 828, 827, 766, 829, 859,
     767, 861, 830, 875, 1176, 831, 1144, 882, 863, 878, 883, 920,
     879, 888, 918, 936, 886, 919, 922, 887, 890, 923, 892, 891,
     940, 893, 1291, 926, 971, 894, 927, 942, 895, 1299, 943, 952,
     994, 975, 950, 995, 1213, 951, 954, 1245, 956, 955, 1307, 957,
     987, 1002, 989, 958]
  , [     1003, 1355, 959, 1272, 1010, 991, 1006, 1011, 1336, 1007, 1016, 1334,
     1276, 1014, 1335, 1277, 1015, 1018, 1339, 1020, 1019, 1371, 1021, 1373,
     1342, 1387, 1022, 1343, 2146, 1023, 1375, 1390, 1395, 1432, 1391, 1400,
     1430, 1448, 1398, 1431, 1434, 1399, 1402, 1435, 1404, 1403, 1452, 1405,
     1540, 1438, 1483, 1406, 1439, 1454, 1407, 1542, 1455, 1464, 1506, 1487,
     1462, 1507, 1547, 1463]
  , [     1466, 2220, 1468, 1467, 1550, 1469, 1499, 1514, 1501, 1470, 1515, 1558,
     1471, 2274, 1522, 1503, 1518, 1523, 1563, 1519, 1528, 1580, 1579, 1526,
     1566, 1611, 1527, 1530, 1582, 1532, 1531, 1583, 1533, 1634, 1615, 1590,
     1534, 1672, 1591, 1535, 1670, 1596, 1595, 1671, 1597, 1627, 1642, 1629,
     1598, 1643, 2359, 1599, 2438, 1650, 1631, 1646, 1651, 1688, 1647, 1656,
     1686, 1704, 1654, 1687]
  , [     1690, 1655, 1658, 1691, 1660, 1659, 1708, 1661, 1798, 1694, 1739, 1662,
     1695, 1710, 1663, 1803, 1711, 1720, 1762, 1743, 1718, 1763, 1811, 1719,
     1722, 1816, 1724, 1723, 1814, 1725, 1755, 1770, 1757, 1726, 1771, 1819,
     1727, 1821, 1778, 1759, 1774, 1779, 1867, 1775, 1784, 1838, 1843, 1782,
     1839, 1848, 1783, 1786, 1846, 1788, 1787, 1847, 1789, 1926, 1852, 1851,
     1790, 1853, 1883, 1791]
  , [     1885, 1854, 1899, 2607, 1855, 2658, 1906, 1887, 1902, 1907, 1944, 1903,
     1912, 1942, 1960, 1910, 1943, 1946, 1911, 1914, 1947, 1916, 1915, 1964,
     1917, 2674, 1950, 1995, 1918, 1951, 1966, 1919, 2710, 1967, 1976, 2018,
     1999, 1974, 2019, 2715, 1975, 1978, 2732, 1980, 1979, 2718, 1981, 2011,
     2026, 2013, 1982, 2027, 2735, 1983, 2786, 2034, 2015, 2030, 2035, 2743,
     2031, 2040, 2748, 2747]
  , [     2038, 2749, 2779, 2039, 2042, 2750, 2044, 2043, 2751, 2045, 2802, 2783,
     2798, 2046, 2891, 2799, 2047, 2862, 2867, 2806, 2863, 2872, 2807, 2810,
     2870, 2812, 2811, 2871, 2813, 2950, 2876, 2875, 2814, 2877, 2907, 2815,
     2909, 2878, 2923, 3224, 2879, 3192, 2930, 2911, 2926, 2931, 2968, 2927,
     2936, 2966, 2984, 2934, 2967, 2970, 2935, 2938, 2971, 2940, 2939, 2988,
     2941, 3339, 2974, 3019]
  , [     2942, 2975, 2990, 2943, 3347, 2991, 3000, 3042, 3023, 2998, 3043, 3261,
     2999, 3002, 3293, 3004, 3003, 3355, 3005, 3035, 3050, 3037, 3006, 3051,
     3403, 3007, 3320, 3058, 3039, 3054, 3059, 3384, 3055, 3064, 3382, 3324,
     3062, 3383, 3325, 3063, 3066, 3387, 3068, 3067, 3419, 3069, 3421, 3390,
     3435, 3070, 3391]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 499,
    maskSum lsU (getMask i) = i + 245 := by decide

theorem M_ok : ∀ i ∈ Finset.range 499,
    maskSum lsU (getMask i) = i + 245 := by
  intro i hi
  have hi' : i < 499 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 245 ≤ n → n ≤ 743 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 245), ?_⟩
  have h := M_ok (n - 245) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 245 ≤ n → n + 245 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 245 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 245 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (245 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37132024
