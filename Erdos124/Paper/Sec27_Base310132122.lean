import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 13, 21, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 13, 21, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `624` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·258 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310132122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 13, 21, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 258

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (13, 1), (21, 1),
   (22, 1), (3, 3), (3, 4), (10, 2), (13, 2),
   (3, 5), (21, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (13, 1), (21, 1),
   (22, 1), (3, 3), (3, 4), (10, 2), (13, 2),
   (3, 5), (21, 2), (22, 2), (3, 6), (10, 3),
   (3, 7), (13, 3), (3, 8), (21, 3), (10, 4),
   (22, 3), (3, 9), (13, 4), (3, 10), (10, 5),
   (3, 11), (21, 4), (22, 4), (13, 5), (3, 12),
   (10, 6), (3, 13), (21, 5), (3, 14), (13, 6),
   (22, 5), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 881 + 258 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     630, 447, 498, 478, 494, 499, 479, 495, 649, 505, 1035, 646,
     502, 638, 647, 503, 508, 651, 507, 509, 770, 772, 658, 660,
     654, 510, 661, 655, 511, 665, 681, 707, 662, 678, 780, 663,
     668, 684, 667, 669, 685, 711, 716, 721, 690, 670, 686, 691,
     671, 687, 724, 697, 723, 725, 694, 796, 729, 695, 700, 726,
     699, 701, 727, 732]
  , [     748, 731, 733, 702, 815, 852, 703, 754, 734, 750, 755, 735,
     751, 828, 761, 827, 829, 758, 860, 876, 759, 764, 830, 763,
     765, 831, 882, 862, 878, 883, 766, 879, 1170, 767, 1166, 1171,
     886, 898, 900, 887, 892, 901, 891, 893, 905, 1175, 1180, 902,
     1179, 894, 903, 908, 895, 907, 909, 960, 1198, 1203, 914, 916,
     910, 915, 917, 911]
  , [     962, 921, 937, 963, 918, 934, 1211, 919, 924, 940, 923, 925,
     941, 967, 972, 977, 946, 926, 942, 947, 927, 943, 980, 953,
     979, 981, 950, 1270, 985, 951, 956, 982, 955, 957, 983, 988,
     1004, 987, 989, 958, 1278, 1391, 959, 1010, 990, 1006, 1011, 991,
     1007, 1399, 1017, 1413, 1403, 1014, 1417, 2048, 1015, 1020, 1550, 1019,
     1021, 1420, 1407, 1419]
  , [     1421, 1472, 1022, 1574, 1426, 1023, 1422, 1427, 1429, 1423, 1474, 1433,
     1449, 1475, 1430, 1446, 1582, 1431, 1436, 1452, 1435, 1437, 1453, 1479,
     1484, 1489, 1458, 1438, 1454, 1459, 1439, 1455, 1492, 1465, 1491, 1493,
     1462, 1598, 1497, 1463, 1468, 1494, 1467, 1469, 1495, 1500, 1516, 1499,
     1501, 1470, 2105, 1654, 1471, 1522, 1502, 1518, 1523, 1503, 1519, 1673,
     1529, 2135, 1670, 1526]
  , [     1662, 1671, 1527, 1532, 1675, 1531, 1533, 1794, 1796, 1682, 1684, 1678,
     1534, 1685, 1679, 1535, 1689, 1705, 1731, 1686, 1702, 1804, 1687, 1692,
     1708, 1691, 1693, 1709, 1735, 1740, 1745, 1714, 1694, 1710, 1715, 1695,
     1711, 1748, 1721, 1747, 1749, 1718, 1820, 1753, 1719, 1724, 1750, 1723,
     1725, 1751, 1756, 1772, 1755, 1757, 1726, 1839, 1876, 1727, 1778, 1758,
     1774, 1779, 1759, 1775]
  , [     1852, 1785, 1851, 1853, 1782, 1884, 1900, 1783, 1788, 1854, 1787, 1789,
     1855, 1906, 1886, 1902, 1907, 1790, 1903, 2238, 1791, 2388, 2239, 1910,
     1922, 1924, 1911, 1916, 1925, 1915, 1917, 1929, 2365, 2294, 1926, 2412,
     1918, 1927, 1932, 1919, 1931, 1933, 1984, 2398, 2414, 1938, 1940, 1934,
     1939, 1941, 1935, 1986, 1945, 1961, 1987, 1942, 1958, 2437, 1943, 1948,
     1964, 1947, 1949, 1965]
  , [     1991, 1996, 2001, 1970, 1950, 1966, 1971, 1951, 1967, 2004, 1977, 2003,
     2005, 1974, 2453, 2009, 1975, 1980, 2006, 1979, 1981, 2007, 2012, 2028,
     2011, 2013, 1982, 2461, 2477, 1983, 2034, 2014, 2030, 2035, 2015, 2031,
     2463, 2041, 2516, 2489, 2038, 2517, 2486, 2039, 2044, 2487, 2043, 2045,
     2491, 2493, 2519, 2524, 2540, 2046, 2525, 2494, 2047, 2678, 2495, 2546,
     2526, 2542, 2547, 2527]
  , [     2543, 2697, 2553, 3083, 2694, 2550, 2686, 2695, 2551, 2556, 2699, 2555,
     2557, 2818, 2820, 2706, 2708, 2702, 2558, 2709, 2703, 2559, 2713, 2729,
     2755, 2710, 2726, 2828, 2711, 2716, 2732, 2715, 2717, 2733, 2759, 2764,
     2769, 2738, 2718, 2734, 2739, 2719, 2735, 2772, 2745, 2771, 2773, 2742,
     2844, 2777, 2743, 2748, 2774, 2747, 2749, 2775, 2780, 2796, 2779, 2781,
     2750, 2863, 2900, 2751]
  , [     2802, 2782, 2798, 2803, 2783, 2799, 2876, 2809, 2875, 2877, 2806, 2908,
     2924, 2807, 2812, 2878, 2811, 2813, 2879, 2930, 2910, 2926, 2931, 2814,
     2927, 3218, 2815, 3214, 3219, 2934, 2946, 2948, 2935, 2940, 2949, 2939,
     2941, 2953, 3223, 3228, 2950, 3227, 2942, 2951, 2956, 2943, 2955, 2957,
     3008, 3246, 3251, 2962, 2964, 2958, 2963, 2965, 2959, 3010, 2969, 2985,
     3011, 2966, 2982, 3259]
  , [     2967, 2972, 2988, 2971, 2973, 2989, 3015, 3020, 3025, 2994, 2974, 2990,
     2995, 2975, 2991, 3028, 3001, 3027, 3029, 2998, 3318, 3033, 2999, 3004,
     3030, 3003, 3005, 3031, 3036, 3052, 3035, 3037, 3006, 3326, 3439, 3007,
     3058, 3038, 3054, 3059, 3039, 3055, 3447, 3065, 3461, 3451, 3062, 3465]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 624,
    maskSum lsU (getMask i) = i + 258 := by decide

theorem M_ok : ∀ i ∈ Finset.range 624,
    maskSum lsU (getMask i) = i + 258 := by
  intro i hi
  have hi' : i < 624 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 258 ≤ n → n ≤ 881 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 258), ?_⟩
  have h := M_ok (n - 258) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 258 ≤ n → n + 258 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 258 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 258 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (258 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310132122
