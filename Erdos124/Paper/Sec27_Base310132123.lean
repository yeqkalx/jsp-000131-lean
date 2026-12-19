import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 13, 21, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 13, 21, 23}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `623` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·259 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310132123

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 13, 21, 23}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 259

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (13, 1), (21, 1),
   (23, 1), (3, 3), (3, 4), (10, 2), (13, 2),
   (3, 5), (21, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (13, 1), (21, 1),
   (23, 1), (3, 3), (3, 4), (10, 2), (13, 2),
   (3, 5), (21, 2), (23, 2), (3, 6), (10, 3),
   (3, 7), (13, 3), (3, 8), (21, 3), (10, 4),
   (23, 3), (3, 9), (13, 4), (3, 10), (10, 5),
   (3, 11), (21, 4), (23, 4), (13, 5), (3, 12),
   (10, 6), (3, 13), (21, 5), (3, 14), (13, 6),
   (23, 5), (10, 7), (3, 15), (3, 16), (13, 7)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 881 + 259 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     630, 447, 478, 500, 494, 479, 501, 495, 1041, 505, 646, 1088,
     502, 638, 652, 503, 508, 653, 507, 509, 772, 658, 660, 654,
     659, 510, 655, 677, 511, 774, 681, 662, 775, 678, 663, 668,
     679, 667, 669, 683, 685, 716, 721, 715, 670, 692, 686, 671,
     693, 687, 718, 697, 725, 719, 694, 729, 795, 695, 700, 813,
     699, 701, 732, 743]
  , [     731, 733, 747, 702, 815, 846, 703, 734, 756, 750, 735, 757,
     751, 828, 761, 827, 829, 758, 871, 859, 759, 764, 830, 763,
     765, 831, 862, 884, 878, 863, 766, 879, 1172, 767, 1171, 1173,
     886, 900, 1177, 887, 892, 1174, 891, 893, 1175, 1180, 902, 1179,
     912, 894, 908, 913, 895, 909, 960, 1204, 1198, 914, 916, 910,
     915, 917, 911, 933]
  , [     921, 1241, 937, 918, 1212, 934, 919, 924, 935, 923, 925, 939,
     941, 972, 977, 971, 926, 948, 942, 927, 949, 943, 974, 953,
     981, 975, 950, 985, 1383, 951, 956, 1276, 955, 957, 988, 999,
     987, 989, 1003, 958, 1278, 1391, 959, 990, 1012, 1006, 991, 1013,
     1007, 1399, 1017, 1549, 1403, 1014, 2048, 1554, 1015, 1020, 1424, 1019,
     1021, 1425, 1407, 1421]
  , [     1472, 1558, 1022, 1426, 1428, 1023, 1427, 1429, 1423, 1445, 1433, 1612,
     1449, 1430, 1566, 1446, 1431, 1436, 1447, 1435, 1437, 1451, 1453, 1484,
     1489, 1483, 1438, 1460, 1454, 1439, 1461, 1455, 1486, 1465, 1493, 1487,
     1462, 1497, 2091, 1463, 1468, 1630, 1467, 1469, 1500, 1511, 1499, 1501,
     1515, 1470, 2105, 1654, 1471, 1502, 1524, 1518, 1503, 1525, 1519, 2107,
     1529, 1670, 2151, 1526]
  , [     1662, 1676, 1527, 1532, 1677, 1531, 1533, 1796, 1682, 1684, 1678, 1683,
     1534, 1679, 1701, 1535, 1798, 1705, 1686, 1799, 1702, 1687, 1692, 1703,
     1691, 1693, 1707, 1709, 1740, 1745, 1739, 1694, 1716, 1710, 1695, 1717,
     1711, 1742, 1721, 1749, 1743, 1718, 1753, 1819, 1719, 1724, 1837, 1723,
     1725, 1756, 1767, 1755, 1757, 1771, 1726, 1839, 1870, 1727, 1758, 1780,
     1774, 1759, 1781, 1775]
  , [     1852, 1785, 1851, 1853, 1782, 1895, 1883, 1783, 1788, 1854, 1787, 1789,
     1855, 1886, 1908, 1902, 1887, 1790, 1903, 2238, 1791, 2382, 2239, 1910,
     1924, 2286, 1911, 1916, 2287, 1915, 1917, 2363, 2365, 1926, 2407, 1936,
     1918, 1932, 1937, 1919, 1933, 1984, 2398, 2420, 1938, 1940, 1934, 1939,
     1941, 1935, 1957, 1945, 2422, 1961, 1942, 2423, 1958, 1943, 1948, 1959,
     1947, 1949, 1963, 1965]
  , [     1996, 2001, 1995, 1950, 1972, 1966, 1951, 1973, 1967, 1998, 1977, 2005,
     1999, 1974, 2009, 2469, 1975, 1980, 2473, 1979, 1981, 2012, 2023, 2011,
     2013, 2027, 1982, 2475, 2477, 1983, 2014, 2036, 2030, 2015, 2037, 2031,
     2485, 2041, 2510, 2489, 2038, 2511, 2486, 2039, 2044, 2487, 2043, 2045,
     2491, 2493, 2524, 2535, 2523, 2046, 2539, 2494, 2047, 2678, 2495, 2526,
     2548, 2542, 2527, 2549]
  , [     2543, 3089, 2553, 2694, 3136, 2550, 2686, 2700, 2551, 2556, 2701, 2555,
     2557, 2820, 2706, 2708, 2702, 2707, 2558, 2703, 2725, 2559, 2822, 2729,
     2710, 2823, 2726, 2711, 2716, 2727, 2715, 2717, 2731, 2733, 2764, 2769,
     2763, 2718, 2740, 2734, 2719, 2741, 2735, 2766, 2745, 2773, 2767, 2742,
     2777, 2843, 2743, 2748, 2861, 2747, 2749, 2780, 2791, 2779, 2781, 2795,
     2750, 2863, 2894, 2751]
  , [     2782, 2804, 2798, 2783, 2805, 2799, 2876, 2809, 2875, 2877, 2806, 2919,
     2907, 2807, 2812, 2878, 2811, 2813, 2879, 2910, 2932, 2926, 2911, 2814,
     2927, 3220, 2815, 3219, 3221, 2934, 2948, 3225, 2935, 2940, 3222, 2939,
     2941, 3223, 3228, 2950, 3227, 2960, 2942, 2956, 2961, 2943, 2957, 3008,
     3252, 3246, 2962, 2964, 2958, 2963, 2965, 2959, 2981, 2969, 3289, 2985,
     2966, 3260, 2982, 2967]
  , [     2972, 2983, 2971, 2973, 2987, 2989, 3020, 3025, 3019, 2974, 2996, 2990,
     2975, 2997, 2991, 3022, 3001, 3029, 3023, 2998, 3033, 3431, 2999, 3004,
     3324, 3003, 3005, 3036, 3047, 3035, 3037, 3051, 3006, 3326, 3439, 3007,
     3038, 3060, 3054, 3039, 3061, 3055, 3447, 3065, 3597, 3451, 3062]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 623,
    maskSum lsU (getMask i) = i + 259 := by decide

theorem M_ok : ∀ i ∈ Finset.range 623,
    maskSum lsU (getMask i) = i + 259 := by
  intro i hi
  have hi' : i < 623 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 259 ≤ n → n ≤ 881 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 259), ?_⟩
  have h := M_ok (n - 259) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 259 ≤ n → n + 259 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 259 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 259 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (259 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310132123
