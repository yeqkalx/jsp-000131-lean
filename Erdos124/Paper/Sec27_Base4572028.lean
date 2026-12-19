import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 20, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 20, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `557` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·193 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4572028

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 20, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 193

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (28, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (28, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (20, 2), (5, 4), (28, 2),
   (4, 5), (7, 4), (5, 5), (4, 6), (20, 3),
   (5, 6), (4, 7), (7, 5), (28, 3), (4, 8),
   (5, 7), (7, 6), (20, 4), (4, 9), (5, 8),
   (28, 4), (7, 7), (4, 10), (5, 9), (20, 5),
   (4, 11), (7, 8), (5, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 749 + 193 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     479, 494, 499, 604, 501, 495, 618, 605, 606, 503, 619, 674,
     607, 505, 506, 675, 508, 623, 507, 780, 509, 510, 666, 781,
     668, 511, 634, 682, 636, 670, 635, 683, 637, 638, 686, 691,
     717, 639, 687, 738, 725, 719, 695, 739, 798, 727, 697, 698,
     799, 700, 730, 699, 732, 701, 702, 746, 733, 734, 703, 747,
     855, 735, 750, 755]
  , [     828, 757, 751, 860, 829, 830, 759, 861, 862, 831, 761, 762,
     863, 764, 883, 763, 885, 765, 766, 1033, 965, 887, 767, 1041,
     924, 889, 890, 938, 892, 926, 891, 939, 893, 894, 942, 947,
     973, 895, 943, 994, 981, 975, 951, 995, 1051, 983, 953, 954,
     1073, 956, 986, 955, 988, 957, 958, 1002, 989, 990, 959, 1003,
     1079, 991, 1006, 1011]
  , [     1081, 1013, 1007, 1084, 1114, 1083, 1015, 1085, 1086, 1130, 1017, 1018,
     1087, 1020, 1186, 1019, 1134, 1021, 1022, 1141, 1135, 1190, 1023, 1221,
     1143, 1178, 1293, 1180, 1145, 1146, 1194, 1148, 1182, 1147, 1195, 1149,
     1150, 1198, 1203, 1229, 1151, 1199, 1250, 1237, 1231, 1207, 1251, 1310,
     1239, 1209, 1210, 1311, 1212, 1242, 1211, 1244, 1213, 1214, 1258, 1245,
     1246, 1215, 1259, 1367]
  , [     1247, 1262, 1267, 1340, 1269, 1263, 1372, 1341, 1342, 1271, 1373, 1374,
     1343, 1273, 1274, 1375, 1276, 1395, 1275, 1397, 1277, 1278, 2135, 1477,
     1399, 1279, 1570, 1436, 1401, 1402, 1450, 1404, 1438, 1403, 1451, 1405,
     1406, 1454, 1459, 1485, 1407, 1455, 1506, 1493, 1487, 1463, 1507, 1612,
     1495, 1465, 1466, 1613, 1468, 1498, 1467, 1500, 1469, 1470, 1514, 1501,
     1502, 1471, 1515, 2175]
  , [     1503, 1518, 1523, 1628, 1525, 1519, 1642, 1629, 1630, 1527, 1643, 1698,
     1631, 1529, 1530, 1699, 1532, 1647, 1531, 1804, 1533, 1534, 1690, 1805,
     1692, 1535, 1658, 1706, 1660, 1694, 1659, 1707, 1661, 1662, 1710, 1715,
     1741, 1663, 1711, 1762, 1749, 1743, 1719, 1763, 1822, 1751, 1721, 1722,
     1823, 1724, 1754, 1723, 1756, 1725, 1726, 1770, 1757, 1758, 1727, 1771,
     1879, 1759, 1774, 1779]
  , [     1852, 1781, 1775, 1884, 1853, 1854, 1783, 1885, 1886, 1855, 1785, 1786,
     1887, 1788, 1907, 1787, 1909, 1789, 1790, 2526, 1989, 1911, 1791, 2527,
     1948, 1913, 1914, 1962, 1916, 1950, 1915, 1963, 1917, 1918, 1966, 1971,
     1997, 1919, 1967, 2018, 2005, 1999, 1975, 2019, 2558, 2007, 1977, 1978,
     2559, 1980, 2010, 1979, 2012, 1981, 1982, 2026, 2013, 2014, 1983, 2027,
     2687, 2015, 2030, 2035]
  , [     2767, 2037, 2031, 2846, 2775, 2745, 2039, 2847, 2748, 2778, 2041, 2042,
     2749, 2044, 2794, 2043, 2782, 2045, 2046, 2903, 2783, 2798, 2047, 2876,
     2805, 2799, 2908, 2877, 2878, 2807, 2909, 2910, 2879, 2809, 2810, 2911,
     2812, 2931, 2811, 2933, 2813, 2814, 3081, 3013, 2935, 2815, 3089, 2972,
     2937, 2938, 2986, 2940, 2974, 2939, 2987, 2941, 2942, 2990, 2995, 3021,
     2943, 2991, 3042, 3029]
  , [     3023, 2999, 3043, 3099, 3031, 3001, 3002, 3121, 3004, 3034, 3003, 3036,
     3005, 3006, 3050, 3037, 3038, 3007, 3051, 3127, 3039, 3054, 3059, 3129,
     3061, 3055, 3132, 3162, 3131, 3063, 3133, 3134, 3178, 3065, 3066, 3135,
     3068, 3234, 3067, 3182, 3069, 3070, 3189, 3183, 3238, 3071, 3269, 3191,
     3226, 3341, 3228, 3193, 3194, 3242, 3196, 3230, 3195, 3243, 3197, 3198,
     3246, 3251, 3277, 3199]
  , [     3247, 3298, 3285, 3279, 3255, 3299, 3358, 3287, 3257, 3258, 3359, 3260,
     3290, 3259, 3292, 3261, 3262, 3306, 3293, 3294, 3263, 3307, 3415, 3295,
     3310, 3315, 3388, 3317, 3311, 3420, 3389, 3390, 3319, 3421, 3422, 3391,
     3321, 3322, 3423, 3324, 3443, 3323, 3445, 3325, 3326]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 557,
    maskSum lsU (getMask i) = i + 193 := by decide

theorem M_ok : ∀ i ∈ Finset.range 557,
    maskSum lsU (getMask i) = i + 193 := by
  intro i hi
  have hi' : i < 557 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 193 ≤ n → n ≤ 749 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 193), ?_⟩
  have h := M_ok (n - 193) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 193 ≤ n → n + 193 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 193 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 193 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (193 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4572028
