import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `582` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·326 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 326

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (18, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (18, 2), (7, 3), (19, 2), (3, 6),
   (10, 3), (3, 7), (7, 4), (18, 3), (3, 8),
   (19, 3), (10, 4), (7, 5), (3, 9), (3, 10),
   (10, 5), (18, 4), (7, 6), (19, 4), (3, 11),
   (3, 12), (7, 7), (10, 6), (3, 13), (18, 5),
   (19, 5), (3, 14), (7, 8), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 907 + 326 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1143, 1147, 1194, 1149, 1179, 1195, 1181, 1150, 1283, 1222, 1151, 1198,
     1204, 1183, 1199, 1205, 1209, 1287, 1234, 1206, 1210, 1235, 1207, 1211,
     1241, 1213, 1299, 1238, 1242, 1214, 1239, 1243, 1215, 1245, 1261, 1303,
     1307, 1246, 1262, 1268, 1247, 1263, 1269, 1273, 1332, 1311, 1270, 1274,
     1337, 1271, 1275, 1334, 1277, 1363, 1335, 1339, 1278, 1341, 1581, 1279,
     1370, 1342, 1367, 1371]
  , [     1343, 1373, 1389, 1419, 1425, 1374, 1390, 1396, 1375, 1391, 1397, 1401,
     1423, 1429, 1398, 1402, 1598, 1399, 1403, 1450, 1405, 1435, 1451, 1437,
     1406, 1646, 1478, 1407, 1454, 1460, 1439, 1455, 1461, 1465, 1658, 1490,
     1462, 1466, 1491, 1463, 1467, 1497, 1469, 1662, 1494, 1498, 1470, 1495,
     1499, 1471, 1501, 1517, 1721, 1799, 1502, 1518, 1524, 1503, 1519, 1525,
     1529, 1725, 1811, 1526]
  , [     1530, 1726, 1527, 1531, 1727, 1533, 1773, 1815, 1819, 1534, 1774, 1780,
     1535, 1775, 1781, 1785, 1844, 1823, 1782, 1786, 1849, 1783, 1787, 1846,
     1789, 1875, 1847, 1851, 1790, 1853, 2453, 1791, 1882, 1854, 1879, 1883,
     1855, 1885, 1901, 1931, 1937, 1886, 1902, 1908, 1887, 1903, 1909, 1913,
     1935, 1941, 1910, 1914, 2514, 1911, 1915, 1962, 1917, 1947, 1963, 1949,
     1918, 2518, 1990, 1919]
  , [     1966, 1972, 1951, 1967, 1973, 1977, 2823, 2002, 1974, 1978, 2003, 1975,
     1979, 2009, 1981, 2835, 2006, 2010, 1982, 2007, 2011, 1983, 2013, 2029,
     2839, 2843, 2014, 2030, 2036, 2015, 2031, 2037, 2041, 2868, 2847, 2038,
     2042, 2873, 2039, 2043, 2870, 2045, 2899, 2871, 2875, 2046, 2877, 4852,
     2047, 2906, 2878, 2903, 2907, 2879, 2909, 2925, 2955, 2961, 2910, 2926,
     2932, 2911, 2927, 2933]
  , [     2937, 2959, 2965, 2934, 2938, 3083, 2935, 2939, 2986, 2941, 2971, 2987,
     2973, 2942, 3087, 3014, 2943, 2990, 2996, 2975, 2991, 2997, 3001, 3099,
     3026, 2998, 3002, 3027, 2999, 3003, 3033, 3005, 3103, 3030, 3034, 3006,
     3031, 3035, 3007, 3037, 3053, 3127, 3131, 3038, 3054, 3060, 3039, 3055,
     3061, 3065, 3163, 3135, 3062, 3066, 3211, 3063, 3067, 3182, 3069, 3167,
     3183, 3189, 3070, 3215]
  , [     3221, 3071, 3194, 5109, 3191, 3195, 3242, 3197, 3227, 3243, 3229, 3198,
     3331, 3270, 3199, 3246, 3252, 3231, 3247, 3253, 3257, 3335, 3282, 3254,
     3258, 3283, 3255, 3259, 3289, 3261, 3347, 3286, 3290, 3262, 3287, 3291,
     3263, 3293, 3309, 3351, 3355, 3294, 3310, 3316, 3295, 3311, 3317, 3321,
     3380, 3359, 3318, 3322, 3385, 3319, 3323, 3382, 3325, 3411, 3383, 3387,
     3326, 3389, 3629, 3327]
  , [     3418, 3390, 3415, 3419, 3391, 3421, 3437, 3467, 3473, 3422, 3438, 3444,
     3423, 3439, 3445, 3449, 3471, 3477, 3446, 3450, 3646, 3447, 3451, 3498,
     3453, 3483, 3499, 3485, 3454, 3694, 3526, 3455, 3502, 3508, 3487, 3503,
     3509, 3513, 3706, 3538, 3510, 3514, 3539, 3511, 3515, 3545, 3517, 3710,
     3542, 3546, 3518, 3543, 3547, 3519, 3549, 3565, 3769, 3847, 3550, 3566,
     3572, 3551, 3567, 3573]
  , [     3577, 3773, 3859, 3574, 3578, 3774, 3575, 3579, 3775, 3581, 3821, 3863,
     3867, 3582, 3822, 3828, 3583, 3823, 3829, 3833, 3892, 3871, 3830, 3834,
     3897, 3831, 3835, 3894, 3837, 3923, 3895, 3899, 3838, 3901, 5876, 3839,
     3930, 3902, 3927, 3931, 3903, 3933, 3949, 3979, 3985, 3934, 3950, 3956,
     3935, 3951, 3957, 3961, 3983, 3989, 3958, 3962, 5950, 3959, 3963, 4010,
     3965, 3995, 4011, 3997]
  , [     3966, 5998, 4038, 3967, 4014, 4020, 3999, 4015, 4021, 4025, 6010, 4050,
     4022, 4026, 4051, 4023, 4027, 4057, 4029, 6014, 4054, 4058, 4030, 4055,
     4059, 4031, 4061, 4077, 6073, 6919, 4062, 4078, 4084, 4063, 4079, 4085,
     4089, 6077, 6931, 4086, 4090, 6078, 4087, 4091, 6079, 4093, 6125, 6935,
     6939, 4094, 6126, 6132, 4095, 6127, 6133, 6137, 6964, 6943, 6134, 6138,
     6969, 6135, 6139, 6966]
  , [     6141, 6995, 6967, 6971, 6142, 6973]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 582,
    maskSum lsU (getMask i) = i + 326 := by decide

theorem M_ok : ∀ i ∈ Finset.range 582,
    maskSum lsU (getMask i) = i + 326 := by
  intro i hi
  have hi' : i < 582 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 326 ≤ n → n ≤ 907 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 326), ?_⟩
  have h := M_ok (n - 326) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 326 ≤ n → n + 326 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 326 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 326 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (326 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37101819
