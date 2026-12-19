import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 18, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 18, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `604` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·317 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101823

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 18, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 317

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (18, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (18, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (18, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (18, 2), (7, 3), (23, 2), (3, 6),
   (10, 3), (3, 7), (7, 4), (18, 3), (3, 8),
   (10, 4), (23, 3), (7, 5), (3, 9), (3, 10),
   (10, 5), (18, 4), (7, 6), (3, 11), (23, 4),
   (3, 12), (7, 7), (10, 6), (3, 13), (18, 5),
   (3, 14), (7, 8), (23, 5), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 920 + 317 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1015, 1019, 1134, 1021, 1139, 1135, 1141, 1022, 1187, 1174, 1023, 1146,
     1175, 1143, 1147, 1181, 1149, 1191, 1195, 1182, 1150, 1223, 1183, 1151,
     1198, 1204, 1203, 1199, 1205, 1209, 1235, 1231, 1206, 1210, 1252, 1207,
     1211, 1242, 1213, 1239, 1243, 1254, 1214, 1264, 1255, 1215, 1246, 1261,
     1328, 1247, 1266, 1262, 1268, 1267, 1263, 1269, 1273, 1332, 1331, 1270,
     1274, 1337, 1271, 1275]
  , [     1334, 1277, 1380, 1335, 1339, 1278, 1341, 1367, 1279, 1382, 1342, 1392,
     1383, 1343, 1374, 1389, 1593, 1375, 1394, 1390, 1396, 1395, 1391, 1397,
     1401, 1443, 1430, 1398, 1402, 1431, 1399, 1403, 1437, 1405, 1447, 1451,
     1438, 1406, 1479, 1439, 1407, 1454, 1460, 1459, 1455, 1461, 1465, 1491,
     1487, 1462, 1466, 1508, 1463, 1467, 1498, 1469, 1495, 1499, 1510, 1470,
     1520, 1511, 1471, 1502]
  , [     1517, 1721, 1503, 1522, 1518, 1524, 1523, 1519, 1525, 1529, 1725, 1751,
     1526, 1530, 1726, 1527, 1531, 1727, 1533, 1773, 1840, 1759, 1534, 1774,
     1780, 1535, 1775, 1781, 1785, 1844, 1843, 1782, 1786, 1849, 1783, 1787,
     1846, 1789, 1892, 1847, 1851, 1790, 1853, 1879, 1791, 1894, 1854, 1904,
     1895, 1855, 1886, 1901, 2475, 1887, 1906, 1902, 1908, 1907, 1903, 1909,
     1913, 1955, 1942, 1910]
  , [     1914, 1943, 1911, 1915, 1949, 1917, 1959, 1963, 1950, 1918, 1991, 1951,
     1919, 1966, 1972, 1971, 1967, 1973, 1977, 2003, 1999, 1974, 1978, 2020,
     1975, 1979, 2010, 1981, 2007, 2011, 2022, 1982, 2032, 2023, 1983, 2014,
     2029, 2864, 2015, 2034, 2030, 2036, 2035, 2031, 2037, 2041, 2868, 2867,
     2038, 2042, 2873, 2039, 2043, 2870, 2045, 2916, 2871, 2875, 2046, 2877,
     2903, 2047, 2918, 2878]
  , [     2928, 2919, 2879, 2910, 2925, 4921, 2911, 2930, 2926, 2932, 2931, 2927,
     2933, 2937, 2979, 2966, 2934, 2938, 2967, 2935, 2939, 2973, 2941, 2983,
     2987, 2974, 2942, 3015, 2975, 2943, 2990, 2996, 2995, 2991, 2997, 3001,
     3027, 3023, 2998, 3002, 3044, 2999, 3003, 3034, 3005, 3031, 3035, 3046,
     3006, 3056, 3047, 3007, 3038, 3053, 3127, 3039, 3058, 3054, 3060, 3059,
     3055, 3061, 3065, 3175]
  , [     3135, 3062, 3066, 5054, 3063, 3067, 3182, 3069, 3187, 3183, 3189, 3070,
     3235, 3222, 3071, 3194, 3223, 3191, 3195, 3229, 3197, 3239, 3243, 3230,
     3198, 3271, 3231, 3199, 3246, 3252, 3251, 3247, 3253, 3257, 3283, 3279,
     3254, 3258, 3300, 3255, 3259, 3290, 3261, 3287, 3291, 3302, 3262, 3312,
     3303, 3263, 3294, 3309, 3376, 3295, 3314, 3310, 3316, 3315, 3311, 3317,
     3321, 3380, 3379, 3318]
  , [     3322, 3385, 3319, 3323, 3382, 3325, 3428, 3383, 3387, 3326, 3389, 3415,
     3327, 3430, 3390, 3440, 3431, 3391, 3422, 3437, 3641, 3423, 3442, 3438,
     3444, 3443, 3439, 3445, 3449, 3491, 3478, 3446, 3450, 3479, 3447, 3451,
     3485, 3453, 3495, 3499, 3486, 3454, 3527, 3487, 3455, 3502, 3508, 3507,
     3503, 3509, 3513, 3539, 3535, 3510, 3514, 3556, 3511, 3515, 3546, 3517,
     3543, 3547, 3558, 3518]
  , [     3568, 3559, 3519, 3550, 3565, 3769, 3551, 3570, 3566, 3572, 3571, 3567,
     3573, 3577, 3773, 3799, 3574, 3578, 3774, 3575, 3579, 3775, 3581, 3821,
     3888, 3807, 3582, 3822, 3828, 3583, 3823, 3829, 3833, 3892, 3891, 3830,
     3834, 3897, 3831, 3835, 3894, 3837, 3940, 3895, 3899, 3838, 3901, 3927,
     3839, 3942, 3902, 3952, 3943, 3903, 3934, 3949, 5945, 3935, 3954, 3950,
     3956, 3955, 3951, 3957]
  , [     3961, 4003, 3990, 3958, 3962, 3991, 3959, 3963, 3997, 3965, 4007, 4011,
     3998, 3966, 4039, 3999, 3967, 4014, 4020, 4019, 4015, 4021, 4025, 4051,
     4047, 4022, 4026, 4068, 4023, 4027, 4058, 4029, 4055, 4059, 4070, 4030,
     4080, 4071, 4031, 4062, 4077, 6073, 4063, 4082, 4078, 4084, 4083, 4079,
     4085, 4089, 6077, 6103, 4086, 4090, 6078, 4087, 4091, 6079, 4093, 6125,
     6960, 6111, 4094, 6126]
  , [     6132, 4095, 6127, 6133, 6137, 6964, 6963, 6134, 6138, 6969, 6135, 6139,
     6966, 6141, 7012, 6967, 6971, 6142, 6973, 6999, 6143, 7014, 6974, 7024,
     7015, 6975, 7006, 7021]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 604,
    maskSum lsU (getMask i) = i + 317 := by decide

theorem M_ok : ∀ i ∈ Finset.range 604,
    maskSum lsU (getMask i) = i + 317 := by
  intro i hi
  have hi' : i < 604 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 317 ≤ n → n ≤ 920 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 317), ?_⟩
  have h := M_ok (n - 317) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 317 ≤ n → n + 317 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 317 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 317 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (317 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37101823
