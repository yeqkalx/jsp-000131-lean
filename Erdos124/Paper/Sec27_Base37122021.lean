import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 20, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 20, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `522` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·219 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37122021

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 20, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 219

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (20, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (20, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (7, 3), (20, 2), (21, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (3, 8), (20, 3),
   (21, 3), (7, 5), (3, 9), (12, 4), (3, 10),
   (7, 6), (20, 4), (3, 11), (21, 4), (12, 5),
   (3, 12), (7, 7), (3, 13), (12, 6), (20, 5),
   (21, 5), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 740 + 219 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     508, 507, 628, 509, 623, 629, 661, 510, 633, 630, 511, 678,
     631, 663, 636, 635, 667, 637, 669, 685, 711, 638, 670, 686,
     639, 671, 687, 693, 722, 718, 697, 694, 719, 725, 695, 788,
     700, 699, 742, 701, 727, 743, 732, 702, 747, 733, 703, 796,
     795, 734, 750, 756, 735, 751, 757, 814, 820, 761, 758, 821,
     850, 759, 825, 764]
  , [     763, 853, 765, 901, 828, 827, 766, 829, 855, 767, 860, 830,
     875, 861, 831, 909, 1081, 862, 878, 884, 863, 879, 885, 917,
     933, 889, 886, 918, 934, 887, 919, 892, 891, 923, 893, 925,
     941, 967, 894, 926, 942, 895, 927, 943, 949, 978, 974, 953,
     950, 975, 981, 951, 1149, 956, 955, 998, 957, 983, 999, 988,
     958, 1003, 989, 959]
  , [     1230, 1209, 990, 1006, 1012, 991, 1007, 1013, 1211, 1254, 1017, 1014,
     1255, 1244, 1015, 1259, 1020, 1019, 1308, 1021, 1246, 1262, 1268, 1022,
     1263, 1269, 1023, 1332, 1273, 1270, 1333, 1362, 1271, 1337, 1276, 1275,
     1365, 1277, 1413, 1340, 1339, 1278, 1341, 1367, 1279, 1372, 1342, 1387,
     1373, 1343, 1421, 2126, 1374, 1390, 1396, 1375, 1391, 1397, 1429, 1445,
     1401, 1398, 1430, 1446]
  , [     1399, 1431, 1404, 1403, 1435, 1405, 1437, 1453, 1479, 1406, 1438, 1454,
     1407, 1439, 1455, 1461, 1490, 1486, 1465, 1462, 1487, 1493, 1463, 1616,
     1468, 1467, 1510, 1469, 1495, 1511, 1500, 1470, 1515, 1501, 1471, 1621,
     1591, 1502, 1518, 1524, 1503, 1519, 1525, 1639, 1628, 1529, 1526, 1629,
     1599, 1527, 2238, 1532, 1531, 1652, 1533, 1647, 1653, 1685, 1534, 1657,
     1654, 1535, 1702, 1655]
  , [     1687, 1660, 1659, 1691, 1661, 1693, 1709, 1735, 1662, 1694, 1710, 1663,
     1695, 1711, 1717, 1746, 1742, 1721, 1718, 1743, 1749, 1719, 1812, 1724,
     1723, 1766, 1725, 1751, 1767, 1756, 1726, 1771, 1757, 1727, 1820, 1819,
     1758, 1774, 1780, 1759, 1775, 1781, 1838, 1844, 1785, 1782, 1845, 1874,
     1783, 1849, 1788, 1787, 1877, 1789, 1925, 1852, 1851, 1790, 1853, 1879,
     1791, 1884, 1854, 1899]
  , [     1885, 1855, 1933, 2494, 1886, 1902, 1908, 1887, 1903, 1909, 1941, 1957,
     1913, 1910, 1942, 1958, 1911, 1943, 1916, 1915, 1947, 1917, 1949, 1965,
     1991, 1918, 1950, 1966, 1919, 1951, 1967, 1973, 2002, 1998, 1977, 1974,
     1999, 2005, 1975, 2715, 1980, 1979, 2022, 1981, 2007, 2023, 2012, 1982,
     2027, 2013, 1983, 2770, 2766, 2014, 2030, 2036, 2015, 2031, 2037, 2748,
     2747, 2041, 2038, 2775]
  , [     2791, 2039, 2750, 2044, 2043, 2751, 2045, 2843, 2782, 2798, 2046, 2783,
     2799, 2047, 2862, 2868, 2809, 2806, 2869, 2898, 2807, 2873, 2812, 2811,
     2901, 2813, 2949, 2876, 2875, 2814, 2877, 2903, 2815, 2908, 2878, 2923,
     2909, 2879, 2957, 3129, 2910, 2926, 2932, 2911, 2927, 2933, 2965, 2981,
     2937, 2934, 2966, 2982, 2935, 2967, 2940, 2939, 2971, 2941, 2973, 2989,
     3015, 2942, 2974, 2990]
  , [     2943, 2975, 2991, 2997, 3026, 3022, 3001, 2998, 3023, 3029, 2999, 3197,
     3004, 3003, 3046, 3005, 3031, 3047, 3036, 3006, 3051, 3037, 3007, 3278,
     3257, 3038, 3054, 3060, 3039, 3055, 3061, 3259, 3302, 3065, 3062, 3303,
     3292, 3063, 3307, 3068, 3067, 3356, 3069, 3294, 3310, 3316, 3070, 3311,
     3317, 3071, 3380, 3321, 3318, 3381, 3410, 3319, 3385, 3324, 3323, 3413,
     3325, 3461, 3388, 3387]
  , [     3326, 3389, 3415, 3327, 3420, 3390, 3435, 3421, 3391, 3469]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 522,
    maskSum lsU (getMask i) = i + 219 := by decide

theorem M_ok : ∀ i ∈ Finset.range 522,
    maskSum lsU (getMask i) = i + 219 := by
  intro i hi
  have hi' : i < 522 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 219 ≤ n → n ≤ 740 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 219), ?_⟩
  have h := M_ok (n - 219) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 219 ≤ n → n + 219 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 219 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 219 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (219 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37122021
