import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 20, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 20, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `473` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·234 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4572026

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 20, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 234

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (26, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (26, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (20, 2), (5, 4), (26, 2),
   (4, 5), (7, 4), (5, 5), (4, 6), (20, 3),
   (5, 6), (4, 7), (7, 5), (26, 3), (4, 8),
   (5, 7), (7, 6), (20, 4), (4, 9), (5, 8),
   (26, 4), (7, 7), (4, 10), (5, 9), (20, 5),
   (4, 11), (7, 8), (5, 10), (26, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 706 + 234 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     739, 695, 727, 742, 817, 697, 698, 730, 700, 732, 699, 731,
     701, 702, 734, 753, 747, 703, 735, 750, 755, 826, 757, 751,
     860, 827, 859, 759, 830, 862, 881, 761, 762, 863, 764, 883,
     763, 885, 765, 766, 919, 934, 887, 767, 921, 922, 889, 890,
     1088, 892, 938, 891, 926, 893, 894, 971, 927, 942, 895, 979,
     949, 943, 975, 1050]
  , [     995, 951, 983, 998, 1066, 953, 954, 986, 956, 988, 955, 987,
     957, 958, 990, 1009, 1003, 959, 991, 1006, 1011, 1126, 1013, 1007,
     1082, 1114, 1084, 1015, 1083, 1115, 1085, 1017, 1018, 1137, 1020, 1087,
     1019, 1134, 1021, 1022, 1141, 1135, 1219, 1023, 1190, 1143, 1297, 1177,
     1178, 1145, 1146, 1299, 1148, 1194, 1147, 1182, 1149, 1150, 1227, 1183,
     1198, 1151, 1235, 1205]
  , [     1199, 1231, 2058, 1251, 1207, 1239, 1254, 1329, 1209, 1210, 1242, 1212,
     1244, 1211, 1243, 1213, 1214, 1246, 1265, 1259, 1215, 1247, 1262, 1267,
     1338, 1269, 1263, 1372, 1339, 1371, 1271, 1342, 1374, 1393, 1273, 1274,
     1375, 1276, 1395, 1275, 1397, 1277, 1278, 1431, 1446, 1399, 1279, 1433,
     1434, 1401, 1402, 1551, 1404, 1450, 1403, 1438, 1405, 1406, 1483, 1439,
     1454, 1407, 1491, 1461]
  , [     1455, 1487, 1565, 1507, 1463, 1495, 1510, 1567, 1465, 1466, 1498, 1468,
     1500, 1467, 1499, 1469, 1470, 1502, 1521, 1515, 1471, 1503, 1518, 1523,
     1628, 1525, 1519, 1597, 1598, 1630, 1527, 1643, 1599, 1631, 1529, 1530,
     1679, 1532, 1647, 1531, 1687, 1533, 1534, 1809, 1689, 1690, 1535, 1658,
     1811, 1660, 1706, 1659, 1694, 1661, 1662, 1739, 1695, 1710, 1663, 1747,
     1717, 1711, 1743, 2421]
  , [     1763, 1719, 1751, 1766, 1841, 1721, 1722, 1754, 1724, 1756, 1723, 1755,
     1725, 1726, 1758, 1777, 1771, 1727, 1759, 1774, 1779, 1850, 1781, 1775,
     1884, 1851, 1883, 1783, 1854, 1886, 1905, 1785, 1786, 1887, 1788, 1907,
     1787, 1909, 1789, 1790, 1943, 1958, 1911, 1791, 1945, 1946, 1913, 1914,
     2549, 1916, 1962, 1915, 1950, 1917, 1918, 1995, 1951, 1966, 1919, 2003,
     1973, 1967, 1999, 2711]
  , [     2019, 1975, 2007, 2022, 2714, 1977, 1978, 2010, 1980, 2012, 1979, 2011,
     1981, 1982, 2014, 2033, 2027, 1983, 2015, 2030, 2035, 2767, 2037, 2031,
     2743, 2775, 2790, 2039, 2745, 2746, 2778, 2041, 2042, 2747, 2044, 2749,
     2043, 2782, 2045, 2046, 2751, 2783, 2798, 2047, 2874, 2805, 2799, 2908,
     2875, 2907, 2807, 2878, 2910, 2929, 2809, 2810, 2911, 2812, 2931, 2811,
     2933, 2813, 2814, 2967]
  , [     2982, 2935, 2815, 2969, 2970, 2937, 2938, 3136, 2940, 2986, 2939, 2974,
     2941, 2942, 3019, 2975, 2990, 2943, 3027, 2997, 2991, 3023, 3098, 3043,
     2999, 3031, 3046, 3114, 3001, 3002, 3034, 3004, 3036, 3003, 3035, 3005,
     3006, 3038, 3057, 3051, 3007, 3039, 3054, 3059, 3174, 3061, 3055, 3130,
     3162, 3132, 3063, 3131, 3163, 3133, 3065, 3066, 3185, 3068, 3135, 3067,
     3182, 3069, 3070, 3189]
  , [     3183, 3267, 3071, 3238, 3191, 3345, 3225, 3226, 3193, 3194, 3347, 3196,
     3242, 3195, 3230, 3197, 3198, 3275, 3231, 3246, 3199, 3283, 3253, 3247,
     3279]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 473,
    maskSum lsU (getMask i) = i + 234 := by decide

theorem M_ok : ∀ i ∈ Finset.range 473,
    maskSum lsU (getMask i) = i + 234 := by
  intro i hi
  have hi' : i < 473 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 234 ≤ n → n ≤ 706 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 234), ?_⟩
  have h := M_ok (n - 234) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 234 ≤ n → n + 234 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 234 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 234 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (234 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4572026
