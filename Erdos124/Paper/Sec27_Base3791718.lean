import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 17, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 17, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `570` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·294 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 17, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 294

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (17, 2), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (17, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (17, 2), (18, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (17, 3), (18, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (3, 10),
   (9, 5), (17, 4), (18, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (7, 7), (17, 5), (3, 13),
   (18, 5), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 863 + 294 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1021, 1102, 1084, 1079, 1022, 1085, 1125, 1023, 1155, 1086, 1126, 1116,
     1087, 1127, 1117, 1133, 1164, 1159, 1118, 1134, 1140, 1119, 1135, 1141,
     1172, 1171, 1167, 1142, 1189, 1148, 1143, 1174, 1149, 1180, 1175, 1191,
     1150, 1197, 2094, 1151, 1182, 1198, 1204, 1183, 1199, 1205, 1229, 1296,
     1292, 1206, 1230, 1212, 1207, 1231, 1213, 1253, 1300, 1299, 1214, 1254,
     1244, 1215, 1255, 1245]
  , [     1261, 1308, 1303, 1246, 1262, 1268, 1247, 1263, 1269, 1326, 1332, 1311,
     1270, 1333, 1276, 1271, 2199, 1277, 1358, 1340, 1335, 1278, 1341, 1381,
     1279, 1411, 1342, 1382, 1372, 1343, 1383, 1373, 1389, 1420, 1415, 1374,
     1390, 1396, 1375, 1391, 1397, 1428, 1427, 1423, 1398, 1445, 1404, 1399,
     1430, 1405, 1436, 1431, 1447, 1406, 1453, 2350, 1407, 1438, 1454, 1460,
     1439, 1455, 1461, 1485]
  , [     1808, 1804, 1462, 1486, 1468, 1463, 1487, 1469, 1509, 1812, 1811, 1470,
     1510, 1500, 1471, 1511, 1501, 1517, 1820, 1815, 1502, 1518, 1524, 1503,
     1519, 1525, 1838, 1844, 1823, 1526, 1845, 1532, 1527, 2455, 1533, 1870,
     1852, 1847, 1534, 1853, 1893, 1535, 1923, 1854, 1894, 1884, 1855, 1895,
     1885, 1901, 1932, 1927, 1886, 1902, 1908, 1887, 1903, 1909, 1940, 1939,
     1935, 1910, 1957, 1916]
  , [     1911, 1942, 1917, 1948, 1943, 1959, 1918, 1965, 2862, 1919, 1950, 1966,
     1972, 1951, 1967, 1973, 1997, 2894, 2876, 1974, 1998, 1980, 1975, 1999,
     1981, 2021, 2918, 2908, 1982, 2022, 2012, 1983, 2023, 2013, 2029, 2926,
     2932, 2014, 2030, 2036, 2015, 2031, 2037, 2934, 2981, 2940, 2038, 2966,
     2044, 2039, 2967, 2045, 2942, 2989, 4919, 2046, 2974, 2990, 2047, 2975,
     2991, 2997, 3021, 3088]
  , [     3084, 2998, 3022, 3004, 2999, 3023, 3005, 3045, 3092, 3091, 3006, 3046,
     3036, 3007, 3047, 3037, 3053, 3100, 3095, 3038, 3054, 3060, 3039, 3055,
     3061, 3118, 3124, 3103, 3062, 3125, 3068, 3063, 5045, 3069, 3150, 3132,
     3127, 3070, 3133, 3173, 3071, 3203, 3134, 3174, 3164, 3135, 3175, 3165,
     3181, 3212, 3207, 3166, 3182, 3188, 3167, 3183, 3189, 3220, 3219, 3215,
     3190, 3237, 3196, 3191]
  , [     3222, 3197, 3228, 3223, 3239, 3198, 3245, 5175, 3199, 3230, 3246, 3252,
     3231, 3247, 3253, 3277, 3344, 3340, 3254, 3278, 3260, 3255, 3279, 3261,
     3301, 3348, 3347, 3262, 3302, 3292, 3263, 3303, 3293, 3309, 3356, 3351,
     3294, 3310, 3316, 3295, 3311, 3317, 3374, 3380, 3359, 3318, 3381, 3324,
     3319, 5301, 3325, 3406, 3388, 3383, 3326, 3389, 3429, 3327, 3459, 3390,
     3430, 3420, 3391, 3431]
  , [     3421, 3437, 3468, 3463, 3422, 3438, 3444, 3423, 3439, 3445, 3476, 3475,
     3471, 3446, 3493, 3452, 3447, 3478, 3453, 3484, 3479, 3495, 3454, 3501,
     5431, 3455, 3486, 3502, 3508, 3487, 3503, 3509, 3533, 3856, 3852, 3510,
     3534, 3516, 3511, 3535, 3517, 3557, 3860, 3859, 3518, 3558, 3548, 3519,
     3559, 3549, 3565, 3868, 3863, 3550, 3566, 3572, 3551, 3567, 3573, 3886,
     3892, 3871, 3574, 3893]
  , [     3580, 3575, 5557, 3581, 3918, 3900, 3895, 3582, 3901, 3941, 3583, 3971,
     3902, 3942, 3932, 3903, 3943, 3933, 3949, 3980, 3975, 3934, 3950, 3956,
     3935, 3951, 3957, 3988, 3987, 3983, 3958, 4005, 3964, 3959, 3990, 3965,
     3996, 3991, 4007, 3966, 4013, 5943, 3967, 3998, 4014, 4020, 3999, 4015,
     4021, 4045, 5951, 5991, 4022, 4046, 4028, 4023, 4047, 4029, 4069, 5983,
     5999, 4030, 4070, 4060]
  , [     4031, 4071, 4061, 4077, 6007, 6038, 4062, 4078, 4084, 4063, 4079, 4085,
     6958, 6015, 6046, 4086, 6068, 4092, 4087, 6069, 4093, 6990, 6972, 6070,
     4094, 6076, 6071, 4095, 6077, 6117, 7014, 7004, 6078, 6118, 6108, 6079,
     6119, 6109, 6125, 7022, 7028, 6110, 6126, 6132, 6111, 6127, 6133, 7030,
     7077, 7036, 6134, 7062, 6140, 6135, 7063, 6141, 7038, 7085]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 570,
    maskSum lsU (getMask i) = i + 294 := by decide

theorem M_ok : ∀ i ∈ Finset.range 570,
    maskSum lsU (getMask i) = i + 294 := by
  intro i hi
  have hi' : i < 570 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 294 ≤ n → n ≤ 863 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 294), ?_⟩
  have h := M_ok (n - 294) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 294 ≤ n → n + 294 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 294 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 294 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (294 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791718
