import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `642` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·233 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 233

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (18, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (15, 3), (8, 4), (18, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (9, 5), (18, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (15, 5), (3, 13), (18, 5),
   (8, 7), (3, 14), (9, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 874 + 233 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     863, 511, 900, 879, 899, 901, 886, 892, 912, 887, 893, 908,
     1031, 903, 909, 894, 914, 916, 895, 910, 917, 1039, 911, 933,
     1046, 918, 924, 1047, 919, 925, 1063, 935, 941, 1054, 926, 948,
     1055, 927, 949, 1071, 943, 973, 1078, 950, 956, 1079, 951, 957,
     1103, 975, 997, 1086, 958, 988, 1087, 959, 989, 1127, 999, 1005,
     1118, 990, 1012, 1119]
  , [     991, 1013, 1135, 1007, 1157, 1142, 1014, 1020, 1143, 1015, 1021, 2151,
     1159, 1165, 1150, 1022, 1172, 1151, 1023, 1173, 1283, 1167, 1189, 2166,
     1174, 1180, 1286, 1175, 1181, 1287, 1191, 1197, 1298, 1182, 1204, 1294,
     1183, 1205, 1295, 1199, 1229, 1302, 1206, 1212, 1303, 1207, 1213, 1319,
     1231, 1253, 1310, 1214, 1244, 1311, 1215, 1245, 1327, 1255, 1261, 1334,
     1246, 1268, 1335, 1247]
  , [     1269, 1359, 1263, 2277, 1342, 1270, 1276, 1343, 1271, 1277, 1383, 1389,
     1409, 1374, 1278, 2292, 1375, 1279, 1412, 1391, 1411, 1413, 1398, 1404,
     1424, 1399, 1405, 1420, 2407, 1415, 1421, 1406, 1426, 1428, 1407, 1422,
     1429, 1795, 1423, 1445, 2422, 1430, 1436, 1798, 1431, 1437, 1799, 1447,
     1453, 1810, 1438, 1460, 1806, 1439, 1461, 1807, 1455, 1485, 1814, 1462,
     1468, 1815, 1463, 1469]
  , [     1831, 1487, 1509, 1822, 1470, 1500, 1823, 1471, 1501, 1839, 1511, 1517,
     1846, 1502, 1524, 1847, 1503, 1525, 1871, 1519, 2533, 1854, 1526, 1532,
     1855, 1527, 1533, 1895, 1901, 1921, 1886, 1534, 2548, 1887, 1535, 1924,
     1903, 1923, 1925, 1910, 1916, 1936, 1911, 1917, 1932, 2919, 1927, 1933,
     1918, 1938, 1940, 1919, 1934, 1941, 2927, 1935, 1957, 2934, 1942, 1948,
     2935, 1943, 1949, 3079]
  , [     1959, 1965, 2942, 1950, 1972, 2943, 1951, 1973, 3087, 1967, 1997, 3094,
     1974, 1980, 3095, 1975, 1981, 3111, 1999, 2021, 3102, 1982, 2012, 3103,
     1983, 2013, 3119, 2023, 2029, 3126, 2014, 2036, 3127, 2015, 2037, 3151,
     2031, 3045, 3134, 2038, 2044, 3135, 2039, 2045, 3175, 3047, 3053, 3166,
     2046, 3060, 3167, 2047, 3061, 3183, 3055, 3205, 3190, 3062, 3068, 3191,
     3063, 3069, 4967, 3207]
  , [     3213, 3198, 3070, 3220, 3199, 3071, 3221, 3331, 3215, 3237, 4982, 3222,
     3228, 3334, 3223, 3229, 3335, 3239, 3245, 3346, 3230, 3252, 3342, 3231,
     3253, 3343, 3247, 3277, 3350, 3254, 3260, 3351, 3255, 3261, 3367, 3279,
     3301, 3358, 3262, 3292, 3359, 3263, 3293, 3375, 3303, 3309, 3382, 3294,
     3316, 3383, 3295, 3317, 3407, 3311, 5093, 3390, 3318, 3324, 3391, 3319,
     3325, 3431, 3437, 3457]
  , [     3422, 3326, 5108, 3423, 3327, 3460, 3439, 3459, 3461, 3446, 3452, 3472,
     3447, 3453, 3468, 6247, 3463, 3469, 3454, 3474, 3476, 3455, 3470, 3477,
     3843, 3471, 3493, 6262, 3478, 3484, 3846, 3479, 3485, 3847, 3495, 3501,
     3858, 3486, 3508, 3854, 3487, 3509, 3855, 3503, 3533, 3862, 3510, 3516,
     3863, 3511, 3517, 3879, 3535, 3557, 3870, 3518, 3548, 3871, 3519, 3549,
     3887, 3559, 3565, 3894]
  , [     3550, 3572, 3895, 3551, 3573, 3919, 3567, 6373, 3902, 3574, 3580, 3903,
     3575, 3581, 3943, 3949, 3969, 3934, 3582, 6388, 3935, 3583, 3972, 3951,
     3971, 3973, 3958, 3964, 3984, 3959, 3965, 3980, 6503, 3975, 3981, 3966,
     3986, 3988, 3967, 3982, 3989, 5891, 3983, 4005, 6518, 3990, 3996, 5894,
     3991, 3997, 5895, 4007, 4013, 5906, 3998, 4020, 5902, 3999, 4021, 5903,
     4015, 4045, 5910, 4022]
  , [     4028, 5911, 4023, 4029, 5927, 4047, 4069, 5918, 4030, 4060, 5919, 4031,
     4061, 5935, 4071, 4077, 5942, 4062, 4084, 5943, 4063, 4085, 5967, 4079,
     6629, 5950, 4086, 4092, 5951, 4087, 4093, 5991, 5997, 6017, 5982, 4094,
     6644, 5983, 4095, 6020, 5999, 6019, 6021, 6006, 6012, 6032, 6007, 6013,
     6028, 7015, 6023, 6029, 6014, 6034, 6036, 6015, 6030, 6037, 7023, 6031,
     6053, 7030, 6038, 6044]
  , [     7031, 6039, 6045, 7175, 6055, 6061, 7038, 6046, 6068, 7039, 6047, 6069,
     7183, 6063, 6093, 7190, 6070, 6076, 7191, 6071, 6077, 7207, 6095, 6117,
     7198, 6078, 6108, 7199, 6079, 6109, 7215, 6119, 6125, 7222, 6110, 6132,
     7223, 6111, 6133, 7247, 6127, 7141, 7230, 6134, 6140, 7231, 6135, 6141,
     7271, 7143, 7149, 7262, 6142, 7156, 7263, 6143, 7157, 7279, 7151, 7301,
     7286, 7158, 7164, 7287]
  , [     7159, 7165]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 642,
    maskSum lsU (getMask i) = i + 233 := by decide

theorem M_ok : ∀ i ∈ Finset.range 642,
    maskSum lsU (getMask i) = i + 233 := by
  intro i hi
  have hi' : i < 642 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 233 ≤ n → n ≤ 874 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 233), ?_⟩
  have h := M_ok (n - 233) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 233 ≤ n → n + 233 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 233 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 233 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (233 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891518
