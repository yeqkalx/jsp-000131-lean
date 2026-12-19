import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 23, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 23, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `558` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·192 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4572324

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 23, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 192

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (23, 1),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (23, 1),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (23, 2), (24, 2), (5, 4),
   (4, 5), (7, 4), (5, 5), (4, 6), (23, 3),
   (24, 3), (5, 6), (4, 7), (7, 5), (4, 8),
   (5, 7), (7, 6), (4, 9), (23, 4), (24, 4),
   (5, 8), (7, 7), (4, 10), (5, 9), (4, 11),
   (7, 8), (23, 5), (24, 5), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 749 + 192 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     447, 479, 495, 572, 501, 502, 603, 573, 574, 503, 622, 674,
     575, 505, 506, 675, 508, 630, 507, 710, 509, 510, 679, 711,
     781, 511, 634, 682, 636, 684, 635, 683, 637, 638, 686, 718,
     692, 639, 687, 719, 693, 694, 726, 742, 812, 695, 727, 743,
     798, 697, 698, 730, 700, 732, 699, 731, 701, 702, 734, 750,
     823, 703, 735, 751]
  , [     825, 757, 758, 828, 860, 827, 759, 829, 830, 862, 761, 762,
     831, 764, 879, 763, 885, 765, 766, 966, 1033, 887, 767, 967,
     1056, 889, 890, 938, 892, 940, 891, 939, 893, 894, 942, 974,
     948, 895, 943, 975, 949, 950, 982, 998, 1050, 951, 983, 999,
     1051, 953, 954, 986, 956, 988, 955, 987, 957, 958, 990, 1006,
     1110, 959, 991, 1007]
  , [     1111, 1013, 1014, 1081, 1082, 1114, 1015, 1116, 1083, 1115, 1017, 1018,
     1118, 1020, 1186, 1019, 1119, 1021, 1022, 1141, 1142, 1190, 1023, 1292,
     1143, 1191, 1223, 1293, 1145, 1146, 1194, 1148, 1196, 1147, 1195, 1149,
     1150, 1198, 1230, 1204, 1151, 1199, 1231, 1205, 1206, 1238, 1254, 1324,
     1207, 1239, 1255, 1310, 1209, 1210, 1242, 1212, 1244, 1211, 1243, 1213,
     1214, 1246, 1262, 1335]
  , [     1215, 1247, 1263, 1337, 1269, 1270, 1340, 1372, 1339, 1271, 1341, 1342,
     1374, 1273, 1274, 1343, 1276, 1391, 1275, 1397, 1277, 1278, 1478, 2135,
     1399, 1279, 1479, 1556, 1401, 1402, 1450, 1404, 1452, 1403, 1451, 1405,
     1406, 1454, 1486, 1460, 1407, 1455, 1487, 1461, 1462, 1494, 1510, 1565,
     1463, 1495, 1511, 1588, 1465, 1466, 1498, 1468, 1500, 1467, 1499, 1469,
     1470, 1502, 1518, 2175]
  , [     1471, 1503, 1519, 1596, 1525, 1526, 1627, 1597, 1598, 1527, 1646, 1698,
     1599, 1529, 1530, 1699, 1532, 1654, 1531, 1734, 1533, 1534, 1703, 1735,
     1805, 1535, 1658, 1706, 1660, 1708, 1659, 1707, 1661, 1662, 1710, 1742,
     1716, 1663, 1711, 1743, 1717, 1718, 1750, 1766, 1836, 1719, 1751, 1767,
     1822, 1721, 1722, 1754, 1724, 1756, 1723, 1755, 1725, 1726, 1758, 1774,
     1847, 1727, 1759, 1775]
  , [     1849, 1781, 1782, 1852, 1884, 1851, 1783, 1853, 1854, 1886, 1785, 1786,
     1855, 1788, 1903, 1787, 1909, 1789, 1790, 1990, 2526, 1911, 1791, 1991,
     2527, 1913, 1914, 1962, 1916, 1964, 1915, 1963, 1917, 1918, 1966, 1998,
     1972, 1919, 1967, 1999, 1973, 1974, 2006, 2022, 2558, 1975, 2007, 2023,
     2559, 1977, 1978, 2010, 1980, 2012, 1979, 2011, 1981, 1982, 2014, 2030,
     2687, 1983, 2015, 2031]
  , [     2742, 2037, 2038, 2860, 2743, 2775, 2039, 2846, 2745, 2746, 2041, 2042,
     2780, 2044, 2779, 2043, 2750, 2045, 2046, 2871, 2751, 2783, 2047, 2873,
     2805, 2806, 2876, 2908, 2875, 2807, 2877, 2878, 2910, 2809, 2810, 2879,
     2812, 2927, 2811, 2933, 2813, 2814, 3014, 3081, 2935, 2815, 3015, 3104,
     2937, 2938, 2986, 2940, 2988, 2939, 2987, 2941, 2942, 2990, 3022, 2996,
     2943, 2991, 3023, 2997]
  , [     2998, 3030, 3046, 3098, 2999, 3031, 3047, 3099, 3001, 3002, 3034, 3004,
     3036, 3003, 3035, 3005, 3006, 3038, 3054, 3158, 3007, 3039, 3055, 3159,
     3061, 3062, 3129, 3130, 3162, 3063, 3164, 3131, 3163, 3065, 3066, 3166,
     3068, 3234, 3067, 3167, 3069, 3070, 3189, 3190, 3238, 3071, 3340, 3191,
     3239, 3271, 3341, 3193, 3194, 3242, 3196, 3244, 3195, 3243, 3197, 3198,
     3246, 3278, 3252, 3199]
  , [     3247, 3279, 3253, 3254, 3286, 3302, 3372, 3255, 3287, 3303, 3358, 3257,
     3258, 3290, 3260, 3292, 3259, 3291, 3261, 3262, 3294, 3310, 3383, 3263,
     3295, 3311, 3385, 3317, 3318, 3388, 3420, 3387, 3319, 3389, 3390, 3422,
     3321, 3322, 3391, 3324, 3439, 3323, 3445, 3325, 3326, 3526]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 558,
    maskSum lsU (getMask i) = i + 192 := by decide

theorem M_ok : ∀ i ∈ Finset.range 558,
    maskSum lsU (getMask i) = i + 192 := by
  intro i hi
  have hi' : i < 558 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 192 ≤ n → n ≤ 749 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 192), ?_⟩
  have h := M_ok (n - 192) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 192 ≤ n → n + 192 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 192 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 192 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (192 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4572324
