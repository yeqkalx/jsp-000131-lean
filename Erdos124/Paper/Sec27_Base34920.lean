import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 9, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 9, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `732` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·241 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base34920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 9, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 241

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (20, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5), (4, 4), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (20, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5), (4, 4), (20, 2), (3, 6), (9, 3),
   (4, 5), (3, 7), (4, 6), (3, 8), (9, 4),
   (20, 3), (4, 7), (3, 9), (3, 10), (9, 5),
   (4, 8), (20, 4), (3, 11), (4, 9), (3, 12),
   (9, 6), (4, 10), (3, 13), (20, 5), (4, 11),
   (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 972 + 241 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     887, 903, 892, 908, 913, 893, 894, 910, 915, 895, 911, 1028,
     931, 917, 918, 961, 962, 919, 934, 924, 1036, 935, 925, 926,
     945, 946, 927, 942, 947, 1059, 943, 977, 978, 949, 950, 979,
     994, 951, 1063, 956, 981, 982, 957, 958, 983, 998, 959, 1071,
     999, 989, 990, 1009, 1010, 991, 1006, 1011, 1084, 1007, 1110, 1085,
     1013, 1014, 1126, 1087]
  , [     1015, 1127, 1020, 1118, 1137, 1021, 1022, 1134, 1139, 1023, 1135, 1156,
     2111, 1141, 1142, 1158, 2142, 1143, 1159, 1148, 1164, 1169, 1149, 1150,
     1166, 1171, 1151, 1167, 1284, 1187, 1173, 1174, 1217, 1218, 1175, 1190,
     1180, 1292, 1191, 1181, 1182, 1201, 1202, 1183, 1198, 1203, 1315, 1199,
     1233, 1234, 1205, 1206, 1235, 1250, 1207, 1319, 1212, 1237, 1238, 1213,
     1214, 1239, 1254, 1215]
  , [     1327, 1255, 1245, 1246, 1265, 1266, 1247, 1262, 1267, 1340, 1263, 1366,
     1341, 1269, 1270, 1382, 1343, 1271, 1383, 1276, 1374, 1393, 1277, 1278,
     1390, 1395, 1279, 1391, 1412, 2367, 1397, 1398, 1414, 2398, 1399, 1415,
     1404, 1420, 1425, 1405, 1406, 1422, 1427, 1407, 1423, 1796, 1443, 1429,
     1430, 1473, 1474, 1431, 1446, 1436, 1804, 1447, 1437, 1438, 1457, 1458,
     1439, 1454, 1459, 1827]
  , [     1455, 1489, 1490, 1461, 1462, 1491, 1506, 1463, 1831, 1468, 1493, 1494,
     1469, 1470, 1495, 1510, 1471, 1839, 1511, 1501, 1502, 1521, 1522, 1503,
     1518, 1523, 1852, 1519, 1878, 1853, 1525, 1526, 1894, 1855, 1527, 1895,
     1532, 1886, 1905, 1533, 1534, 1902, 1907, 1535, 1903, 1924, 2879, 1909,
     1910, 1926, 2910, 1911, 1927, 1916, 1932, 1937, 1917, 1918, 1934, 1939,
     1919, 1935, 2950, 1955]
  , [     1941, 1942, 1985, 1986, 1943, 1958, 1948, 2958, 1959, 1949, 1950, 1969,
     1970, 1951, 1966, 1971, 3010, 1967, 2001, 2002, 1973, 1974, 2003, 2018,
     1975, 2994, 1980, 2005, 2006, 1981, 1982, 2007, 2022, 1983, 2998, 2023,
     2013, 2014, 2033, 2034, 2015, 2030, 2035, 3006, 2031, 3046, 3007, 2037,
     2038, 3037, 3038, 2039, 3058, 2044, 3054, 3059, 2045, 2046, 3158, 3133,
     2047, 3062, 3174, 3135]
  , [     3063, 3175, 3068, 3166, 3185, 3069, 3070, 3182, 3187, 3071, 3183, 3204,
     4501, 3189, 3190, 3206, 4503, 3191, 3207, 3196, 3212, 3217, 3197, 3198,
     3214, 3219, 3199, 3215, 3332, 3235, 3221, 3222, 3265, 3266, 3223, 3238,
     3228, 3340, 3239, 3229, 3230, 3249, 3250, 3231, 3246, 3251, 3363, 3247,
     3281, 3282, 3253, 3254, 3283, 3298, 3255, 3367, 3260, 3285, 3286, 3261,
     3262, 3287, 3302, 3263]
  , [     3375, 3303, 3293, 3294, 3313, 3314, 3295, 3310, 3315, 3388, 3311, 3414,
     3389, 3317, 3318, 3430, 3391, 3319, 3431, 3324, 3422, 3441, 3325, 3326,
     3438, 3443, 3327, 3439, 3460, 5013, 3445, 3446, 3462, 5015, 3447, 3463,
     3452, 3468, 3473, 3453, 3454, 3470, 3475, 3455, 3471, 3844, 3491, 3477,
     3478, 3521, 3522, 3479, 3494, 3484, 3852, 3495, 3485, 3486, 3505, 3506,
     3487, 3502, 3507, 3875]
  , [     3503, 3537, 3538, 3509, 3510, 3539, 3554, 3511, 3879, 3516, 3541, 3542,
     3517, 3518, 3543, 3558, 3519, 3887, 3559, 3549, 3550, 3569, 3570, 3551,
     3566, 3571, 3900, 3567, 3926, 3901, 3573, 3574, 3942, 3903, 3575, 3943,
     3580, 3934, 3953, 3581, 3582, 3950, 3955, 3583, 3951, 3972, 5269, 3957,
     3958, 3974, 5271, 3959, 3975, 3964, 3980, 3985, 3965, 3966, 3982, 3987,
     3967, 3983, 5411, 4003]
  , [     3989, 3990, 4033, 4034, 3991, 4006, 3996, 5415, 4007, 3997, 3998, 4017,
     4018, 3999, 4014, 4019, 5423, 4015, 4049, 4050, 4021, 4022, 4051, 4066,
     4023, 5436, 4028, 4053, 4054, 4029, 4030, 4055, 4070, 4031, 5479, 4071,
     4061, 4062, 4081, 4082, 4063, 4078, 4083, 5487, 4079, 6463, 5493, 4085,
     4086, 6494, 5495, 4087, 5500, 4092, 5521, 5501, 4093, 4094, 5523, 5503,
     4095, 5892, 5539, 5525]
  , [     5526, 5569, 5570, 5527, 5542, 5532, 5900, 5543, 5533, 5534, 5553, 5554,
     5535, 5550, 5555, 5923, 5551, 5585, 5586, 5557, 5558, 5587, 5602, 5559,
     5927, 5564, 5589, 5590, 5565, 5566, 5591, 5606, 5567, 5935, 5607, 5597,
     5598, 5617, 5618, 5599, 5614, 5619, 5948, 5615, 5974, 5949, 5621, 5622,
     5990, 5951, 5623, 5991, 5628, 5982, 6001, 5629, 5630, 5998, 6003, 5631,
     5999, 6020, 6975, 6005]
  , [     6006, 6022, 7006, 6007, 6023, 6012, 6028, 6033, 6013, 6014, 6030, 6035,
     6015, 6031, 7046, 6051, 6037, 6038, 6081, 6082, 6039, 6054, 6044, 7054,
     6055, 6045, 6046, 6065, 6066, 6047, 6062, 6067, 7106, 6063, 6097, 6098,
     6069, 6070, 6099, 6114, 6071, 7090, 6076, 6101, 6102, 6077, 6078, 6103,
     6118, 6079, 7094, 6119, 6109, 6110, 6129, 6130, 6111, 6126, 6131, 7102,
     6127, 7142, 7103, 6133]
  , [     6134, 7133, 7134, 6135, 7154, 6140, 7150, 7155, 6141, 6142, 7254, 7229,
     6143, 7158, 7270, 7231, 7159, 7271, 7164, 7262, 7281, 7165, 7166, 7278,
     7283, 7167, 7279, 7300]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 732,
    maskSum lsU (getMask i) = i + 241 := by decide

theorem M_ok : ∀ i ∈ Finset.range 732,
    maskSum lsU (getMask i) = i + 241 := by
  intro i hi
  have hi' : i < 732 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 241 ≤ n → n ≤ 972 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 241), ?_⟩
  have h := M_ok (n - 241) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 241 ≤ n → n + 241 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 241 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 241 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (241 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 9, 20}`. -/
def D₁ : Finset ℕ := {3, 4, 9, 20}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 461 / 456 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2285 / 456 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base34920
