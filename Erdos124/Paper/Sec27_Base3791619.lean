import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 16, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 16, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `654` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·245 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791619

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 16, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 245

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (7, 3), (19, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (16, 3), (3, 8),
   (9, 4), (19, 3), (7, 5), (3, 9), (3, 10),
   (9, 5), (16, 4), (7, 6), (19, 4), (3, 11),
   (3, 12), (9, 6), (7, 7), (16, 5), (3, 13),
   (19, 5), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 898 + 245 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     893, 919, 964, 925, 894, 965, 941, 895, 946, 966, 927, 947,
     967, 943, 973, 993, 978, 950, 974, 956, 951, 975, 957, 1038,
     997, 982, 958, 988, 983, 959, 989, 999, 1052, 1005, 990, 1010,
     1063, 991, 1011, 1054, 1007, 1094, 1055, 1075, 1014, 1071, 1020, 1015,
     1106, 1021, 1102, 1084, 1079, 1022, 1085, 2079, 1023, 1110, 1086, 1116,
     1111, 1087, 1117, 1127]
  , [     2108, 1133, 1118, 1138, 1165, 1119, 1139, 2110, 1135, 1171, 1216, 1167,
     1142, 1217, 1148, 1143, 2162, 1149, 1175, 1220, 1181, 1150, 1221, 1197,
     1151, 1202, 1222, 1183, 1203, 1223, 1199, 1229, 1249, 1234, 1206, 1230,
     1212, 1207, 1231, 1213, 1294, 1253, 1238, 1214, 1244, 1239, 1215, 1245,
     1255, 1308, 1261, 1246, 1266, 1319, 1247, 1267, 1310, 1263, 1350, 1311,
     1331, 1270, 1327, 1276]
  , [     1271, 1362, 1277, 1358, 1340, 1335, 1278, 1341, 2335, 1279, 1366, 1342,
     1372, 1367, 1343, 1373, 1383, 2364, 1389, 1374, 1394, 1421, 1375, 1395,
     2366, 1391, 1427, 1472, 1423, 1398, 1473, 1404, 1399, 2418, 1405, 1431,
     1476, 1437, 1406, 1477, 1453, 1407, 1458, 1478, 1439, 1459, 1479, 1455,
     1485, 1505, 1490, 1462, 1486, 1468, 1463, 1487, 1469, 1806, 1509, 1494,
     1470, 1500, 1495, 1471]
  , [     1501, 1511, 1820, 1517, 1502, 1522, 1831, 1503, 1523, 1822, 1519, 1862,
     1823, 1843, 1526, 1839, 1532, 1527, 1874, 1533, 1870, 1852, 1847, 1534,
     1853, 2847, 1535, 1878, 1854, 1884, 1879, 1855, 1885, 1895, 2876, 1901,
     1886, 1906, 1933, 1887, 1907, 2878, 1903, 1939, 1984, 1935, 1910, 1985,
     1916, 1911, 2930, 1917, 1943, 1988, 1949, 1918, 1989, 1965, 1919, 1970,
     1990, 1951, 1971, 1991]
  , [     1967, 1997, 2017, 2002, 1974, 1998, 1980, 1975, 1999, 1981, 2975, 2021,
     2006, 1982, 2012, 2007, 1983, 2013, 2023, 3004, 2029, 2014, 2034, 3086,
     2015, 2035, 3006, 2031, 3031, 3007, 3037, 2038, 3100, 2044, 2039, 3058,
     2045, 3039, 3059, 3102, 2046, 3142, 3103, 2047, 3062, 3119, 3068, 3063,
     3154, 3069, 3150, 3132, 3127, 3070, 3133, 4605, 3071, 3158, 3134, 3164,
     3159, 3135, 3165, 3175]
  , [     4926, 3181, 3166, 3186, 3213, 3167, 3187, 4973, 3183, 3219, 3264, 3215,
     3190, 3265, 3196, 3191, 5056, 3197, 3223, 3268, 3229, 3198, 3269, 3245,
     3199, 3250, 3270, 3231, 3251, 3271, 3247, 3277, 3297, 3282, 3254, 3278,
     3260, 3255, 3279, 3261, 3342, 3301, 3286, 3262, 3292, 3287, 3263, 3293,
     3303, 3356, 3309, 3294, 3314, 3367, 3295, 3315, 3358, 3311, 3398, 3359,
     3379, 3318, 3375, 3324]
  , [     3319, 3410, 3325, 3406, 3388, 3383, 3326, 3389, 5117, 3327, 3414, 3390,
     3420, 3415, 3391, 3421, 3431, 5182, 3437, 3422, 3442, 3469, 3423, 3443,
     5229, 3439, 3475, 3520, 3471, 3446, 3521, 3452, 3447, 5312, 3453, 3479,
     3524, 3485, 3454, 3525, 3501, 3455, 3506, 3526, 3487, 3507, 3527, 3503,
     3533, 3553, 3538, 3510, 3534, 3516, 3511, 3535, 3517, 3854, 3557, 3542,
     3518, 3548, 3543, 3519]
  , [     3549, 3559, 3868, 3565, 3550, 3570, 3879, 3551, 3571, 3870, 3567, 3910,
     3871, 3891, 3574, 3887, 3580, 3575, 3922, 3581, 3918, 3900, 3895, 3582,
     3901, 5373, 3583, 3926, 3902, 3932, 3927, 3903, 3933, 3943, 5438, 3949,
     3934, 3954, 3981, 3935, 3955, 5485, 3951, 3987, 4032, 3983, 3958, 4033,
     3964, 3959, 5568, 3965, 3991, 4036, 3997, 3966, 4037, 4013, 3967, 4018,
     4038, 3999, 4019, 4039]
  , [     4015, 4045, 4065, 4050, 4022, 4046, 4028, 4023, 4047, 4029, 5558, 4069,
     4054, 4030, 4060, 4055, 4031, 4061, 4071, 5566, 4077, 4062, 4082, 5597,
     4063, 4083, 5613, 4079, 5618, 5927, 5599, 4086, 5918, 4092, 4087, 5919,
     4093, 5622, 5935, 5628, 4094, 5970, 5629, 4095, 5948, 5943, 5630, 5949,
     6943, 5631, 5974, 5950, 5980, 5975, 5951, 5981, 5991, 6972, 5997, 5982,
     6002, 6029, 5983, 6003]
  , [     6974, 5999, 6035, 6080, 6031, 6006, 6081, 6012, 6007, 7026, 6013, 6039,
     6084, 6045, 6014, 6085, 6061, 6015, 6066, 6086, 6047, 6067, 6087, 6063,
     6093, 6113, 6098, 6070, 6094, 6076, 6071, 6095, 6077, 7071, 6117, 6102,
     6078, 6108, 6103, 6079, 6109, 6119, 7100, 6125, 6110, 6130, 7182, 6111,
     6131, 7102, 6127, 7127, 7103, 7133, 6134, 7196, 6140, 6135, 7154, 6141,
     7135, 7155, 7198, 6142]
  , [     7238, 7199, 6143, 7158, 7215, 7164, 7159, 7250, 7165, 7246, 7228, 7223,
     7166, 7229]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 654,
    maskSum lsU (getMask i) = i + 245 := by decide

theorem M_ok : ∀ i ∈ Finset.range 654,
    maskSum lsU (getMask i) = i + 245 := by
  intro i hi
  have hi' : i < 654 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 245 ≤ n → n ≤ 898 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 245), ?_⟩
  have h := M_ok (n - 245) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 245 ≤ n → n + 245 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 245 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 245 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (245 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791619
