import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `508` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·242 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 242

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (19, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (19, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (19, 2), (20, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (8, 4), (3, 8), (19, 3),
   (20, 3), (3, 9), (12, 4), (8, 5), (3, 10),
   (19, 4), (20, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (3, 13), (8, 7), (19, 5), (12, 6),
   (20, 5), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 749 + 242 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     639, 511, 662, 678, 707, 663, 668, 684, 667, 669, 685, 788,
     720, 690, 670, 686, 691, 671, 687, 790, 697, 724, 694, 723,
     725, 695, 700, 729, 699, 701, 742, 798, 727, 732, 702, 731,
     733, 703, 852, 822, 754, 734, 750, 755, 735, 751, 829, 761,
     1074, 758, 860, 830, 759, 764, 831, 763, 765, 882, 862, 878,
     883, 766, 879, 1083]
  , [     767, 1126, 886, 903, 908, 887, 892, 909, 891, 893, 914, 916,
     910, 915, 894, 911, 1135, 895, 937, 918, 934, 963, 919, 924,
     940, 923, 925, 941, 1170, 976, 946, 926, 942, 947, 927, 943,
     1193, 953, 980, 950, 979, 981, 951, 956, 985, 955, 957, 998,
     1202, 983, 988, 958, 987, 989, 959, 1209, 1236, 1010, 990, 1006,
     1011, 991, 1007, 1211]
  , [     1017, 1254, 1014, 1239, 1244, 1015, 1020, 1245, 1019, 1021, 1334, 1266,
     1246, 1262, 1022, 1247, 1263, 1023, 1273, 2068, 1270, 1372, 1342, 1271,
     1276, 1343, 1275, 1277, 1394, 1374, 1390, 1395, 1278, 1391, 1542, 1279,
     1552, 1398, 1415, 1420, 1399, 1404, 1421, 1403, 1405, 1426, 1428, 1422,
     1427, 1406, 1423, 1561, 1407, 1449, 1430, 1446, 1475, 1431, 1436, 1452,
     1435, 1437, 1453, 1616]
  , [     1488, 1458, 1438, 1454, 1459, 1439, 1455, 1593, 1465, 1492, 1462, 1491,
     1493, 1463, 1468, 1497, 1467, 1469, 1510, 1623, 1495, 1500, 1470, 1499,
     1501, 1471, 1668, 1650, 1522, 1502, 1518, 1523, 1503, 1519, 1657, 1529,
     1654, 1526, 1676, 1655, 1527, 1532, 1659, 1531, 1533, 1684, 1678, 1683,
     1662, 1534, 2231, 1663, 1535, 1686, 1702, 1731, 1687, 1692, 1708, 1691,
     1693, 1709, 1812, 1744]
  , [     1714, 1694, 1710, 1715, 1695, 1711, 1814, 1721, 1748, 1718, 1747, 1749,
     1719, 1724, 1753, 1723, 1725, 1766, 1822, 1751, 1756, 1726, 1755, 1757,
     1727, 1876, 1846, 1778, 1758, 1774, 1779, 1759, 1775, 1853, 1785, 2450,
     1782, 1884, 1854, 1783, 1788, 1855, 1787, 1789, 1906, 1886, 1902, 1907,
     1790, 1903, 2459, 1791, 2477, 1910, 1927, 1932, 1911, 1916, 1933, 1915,
     1917, 1938, 1940, 1934]
  , [     1939, 1918, 1935, 2487, 1919, 1961, 1942, 1958, 1987, 1943, 1948, 1964,
     1947, 1949, 1965, 2495, 2000, 1970, 1950, 1966, 1971, 1951, 1967, 2543,
     1977, 2004, 1974, 2003, 2005, 1975, 1980, 2009, 1979, 1981, 2022, 2708,
     2007, 2012, 1982, 2011, 2013, 1983, 2559, 2710, 2034, 2014, 2030, 2035,
     2015, 2031, 2717, 2041, 2836, 2038, 2738, 2718, 2039, 2044, 2719, 2043,
     2045, 2745, 2772, 2742]
  , [     2771, 2046, 2743, 2748, 2047, 2747, 2749, 2790, 2846, 2775, 2780, 2750,
     2779, 2781, 2751, 2900, 2870, 2802, 2782, 2798, 2803, 2783, 2799, 2877,
     2809, 3122, 2806, 2908, 2878, 2807, 2812, 2879, 2811, 2813, 2930, 2910,
     2926, 2931, 2814, 2927, 3131, 2815, 3174, 2934, 2951, 2956, 2935, 2940,
     2957, 2939, 2941, 2962, 2964, 2958, 2963, 2942, 2959, 3183, 2943, 2985,
     2966, 2982, 3011, 2967]
  , [     2972, 2988, 2971, 2973, 2989, 3218, 3024, 2994, 2974, 2990, 2995, 2975,
     2991, 3241, 3001, 3028, 2998, 3027, 3029, 2999, 3004, 3033, 3003, 3005,
     3046, 3250, 3031, 3036, 3006, 3035, 3037, 3007, 3257, 3284, 3058, 3038,
     3054, 3059, 3039, 3055, 3259, 3065, 3302, 3062, 3287, 3292, 3063, 3068,
     3293, 3067, 3069, 3382, 3314, 3294, 3310, 3070, 3295, 3311, 3071, 3321]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 508,
    maskSum lsU (getMask i) = i + 242 := by decide

theorem M_ok : ∀ i ∈ Finset.range 508,
    maskSum lsU (getMask i) = i + 242 := by
  intro i hi
  have hi' : i < 508 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 242 ≤ n → n ≤ 749 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 242), ?_⟩
  have h := M_ok (n - 242) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 242 ≤ n → n + 242 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 242 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 242 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (242 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121920
