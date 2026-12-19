import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 16, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 16, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `606` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·267 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 16, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 267

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (16, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (16, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (18, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (8, 4), (16, 3), (18, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (3, 10),
   (9, 5), (16, 4), (18, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (16, 5), (3, 13), (18, 5),
   (8, 7), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 872 + 267 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1042, 926, 948, 942, 927, 949, 943, 973, 2065, 1046, 950, 956,
     974, 951, 957, 975, 997, 2069, 1054, 958, 988, 998, 959, 989,
     999, 1005, 2077, 1078, 990, 1012, 1006, 991, 1013, 1007, 2079, 2101,
     1086, 1014, 1020, 1087, 1015, 1021, 1133, 1153, 2109, 1118, 1022, 1134,
     1119, 1023, 1135, 1155, 1157, 2141, 1142, 1148, 1168, 1143, 1149, 1169,
     1159, 1165, 2165, 1150]
  , [     1170, 1172, 1151, 1171, 1173, 1167, 1189, 2173, 2193, 1174, 1180, 1190,
     1175, 1181, 1191, 1197, 2195, 1298, 1182, 1204, 1198, 1183, 1205, 1199,
     1229, 2199, 1302, 1206, 1212, 1230, 1207, 1213, 1231, 1253, 2207, 1310,
     1214, 1244, 1254, 1215, 1245, 1255, 1261, 2231, 1334, 1246, 1268, 1262,
     1247, 1269, 1263, 2278, 2239, 1342, 1270, 1276, 1343, 1271, 1277, 1389,
     1409, 2271, 1374, 1278]
  , [     1390, 1375, 1279, 1391, 1411, 1413, 2295, 1398, 1404, 1424, 1399, 1405,
     1425, 1415, 1421, 2303, 1406, 1426, 1428, 1407, 1427, 1429, 1423, 1445,
     2429, 2449, 1430, 1436, 1446, 1431, 1437, 1447, 1453, 2451, 1810, 1438,
     1460, 1454, 1439, 1461, 1455, 1485, 2455, 1814, 1462, 1468, 1486, 1463,
     1469, 1487, 1509, 2463, 1822, 1470, 1500, 1510, 1471, 1501, 1511, 1517,
     2487, 1846, 1502, 1524]
  , [     1518, 1503, 1525, 1519, 2534, 2495, 1854, 1526, 1532, 1855, 1527, 1533,
     1901, 1921, 2527, 1886, 1534, 1902, 1887, 1535, 1903, 1923, 1925, 2551,
     1910, 1916, 1936, 1911, 1917, 1937, 1927, 1933, 2559, 1918, 1938, 1940,
     1919, 1939, 1941, 1935, 1957, 2941, 2961, 1942, 1948, 1958, 1943, 1949,
     1959, 1965, 2963, 2965, 1950, 1972, 1966, 1951, 1973, 1967, 1997, 2967,
     2973, 1974, 1980, 1998]
  , [     1975, 1981, 1999, 2021, 2975, 2997, 1982, 2012, 2022, 1983, 2013, 2023,
     2029, 2999, 3005, 2014, 2036, 2030, 2015, 2037, 2031, 3046, 3007, 3037,
     2038, 2044, 4927, 2039, 2045, 3060, 3054, 3039, 3061, 2046, 4974, 4959,
     2047, 3062, 3068, 3135, 3063, 3069, 3181, 3201, 4983, 3166, 3070, 3182,
     3167, 3071, 3183, 3203, 3205, 4991, 3190, 3196, 3216, 3191, 3197, 3217,
     3207, 3213, 5030, 3198]
  , [     3218, 3220, 3199, 3219, 3221, 3215, 3237, 5038, 5023, 3222, 3228, 3238,
     3223, 3229, 3239, 3245, 5070, 3346, 3230, 3252, 3246, 3231, 3253, 3247,
     3277, 5094, 3350, 3254, 3260, 3278, 3255, 3261, 3279, 3301, 5102, 3358,
     3262, 3292, 3302, 3263, 3293, 3303, 3309, 5183, 3382, 3294, 3316, 3310,
     3295, 3317, 3311, 5230, 5215, 3390, 3318, 3324, 3391, 3319, 3325, 3437,
     3457, 5239, 3422, 3326]
  , [     3438, 3423, 3327, 3439, 3459, 3461, 5247, 3446, 3452, 3472, 3447, 3453,
     3473, 3463, 3469, 5286, 3454, 3474, 3476, 3455, 3475, 3477, 3471, 3493,
     5294, 5279, 3478, 3484, 3494, 3479, 3485, 3495, 3501, 5326, 3858, 3486,
     3508, 3502, 3487, 3509, 3503, 3533, 5350, 3862, 3510, 3516, 3534, 3511,
     3517, 3535, 3557, 5358, 3870, 3518, 3548, 3558, 3519, 3549, 3559, 3565,
     5439, 3894, 3550, 3572]
  , [     3566, 3551, 3573, 3567, 5486, 5471, 3902, 3574, 3580, 3903, 3575, 3581,
     3949, 3969, 5495, 3934, 3582, 3950, 3935, 3583, 3951, 3971, 3973, 5503,
     3958, 3964, 3984, 3959, 3965, 3985, 3975, 3981, 5542, 3966, 3986, 3988,
     3967, 3987, 3989, 3983, 4005, 5550, 5535, 3990, 3996, 4006, 3991, 3997,
     4007, 4013, 5582, 5559, 3998, 4020, 4014, 3999, 4021, 4015, 4045, 5606,
     5567, 4022, 4028, 4046]
  , [     4023, 4029, 4047, 4069, 5614, 5599, 4030, 4060, 4070, 4031, 4061, 4071,
     4077, 5951, 5623, 4062, 4084, 4078, 4063, 4085, 4079, 5998, 5983, 5631,
     4086, 4092, 6021, 4087, 4093, 6012, 6032, 6007, 6013, 4094, 6023, 6029,
     4095, 6014, 6034, 6036, 6015, 6035, 6037, 6031, 6053, 7037, 7057, 6038,
     6044, 6054, 6039, 6045, 6055, 6061, 7059, 7061, 6046, 6068, 6062, 6047,
     6069, 6063, 6093, 7063]
  , [     7069, 6070, 6076, 6094, 6071, 6077, 6095, 6117, 7071, 7093, 6078, 6108,
     6118, 6079, 6109, 6119, 6125, 7095, 7101, 6110, 6132, 6126, 6111, 6133,
     6127, 7142, 7103, 7133, 6134, 6140]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 606,
    maskSum lsU (getMask i) = i + 267 := by decide

theorem M_ok : ∀ i ∈ Finset.range 606,
    maskSum lsU (getMask i) = i + 267 := by
  intro i hi
  have hi' : i < 606 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 267 ≤ n → n ≤ 872 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 267), ?_⟩
  have h := M_ok (n - 267) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 267 ≤ n → n + 267 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 267 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 267 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (267 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891618
