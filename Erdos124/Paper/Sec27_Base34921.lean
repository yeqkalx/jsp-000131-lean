import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 9, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 9, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `772` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·242 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base34921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 9, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 242

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (21, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5), (4, 4), (21, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (21, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5), (4, 4), (21, 2), (3, 6), (9, 3),
   (4, 5), (3, 7), (4, 6), (3, 8), (9, 4),
   (21, 3), (4, 7), (3, 9), (3, 10), (9, 5),
   (4, 8), (3, 11), (21, 4), (4, 9), (3, 12),
   (9, 6), (4, 10), (3, 13), (21, 5), (4, 11),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 1013 + 242 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     887, 1024, 892, 913, 914, 893, 894, 915, 929, 895, 1028, 960,
     917, 918, 932, 962, 919, 933, 924, 1036, 964, 925, 926, 940,
     945, 927, 941, 942, 947, 972, 943, 978, 973, 949, 950, 993,
     975, 951, 1053, 956, 982, 996, 957, 958, 997, 988, 959, 1071,
     989, 990, 1004, 1009, 991, 1005, 1006, 1011, 1084, 1007, 1124, 1085,
     1013, 1014, 1116, 1087]
  , [     1015, 1117, 1020, 1132, 1137, 1021, 1022, 1134, 1139, 1023, 1135, 2140,
     2111, 1141, 1142, 2142, 2156, 1143, 1280, 1148, 1169, 1170, 1149, 1150,
     1171, 1185, 1151, 1284, 1216, 1173, 1174, 1188, 1218, 1175, 1189, 1180,
     1292, 1220, 1181, 1182, 1196, 1201, 1183, 1197, 1198, 1203, 1228, 1199,
     1234, 1229, 1205, 1206, 1249, 1231, 1207, 1309, 1212, 1238, 1252, 1213,
     1214, 1253, 1244, 1215]
  , [     1327, 1245, 1246, 1260, 1265, 1247, 1261, 1262, 1267, 1340, 1263, 1380,
     1341, 1269, 1270, 1372, 1343, 1271, 1373, 1276, 1388, 1393, 1277, 1278,
     1390, 1395, 1279, 1391, 2396, 2367, 1397, 1398, 2300, 2412, 1399, 1792,
     1404, 1425, 1426, 1405, 1406, 1427, 1441, 1407, 1796, 1472, 1429, 1430,
     1444, 1474, 1431, 1445, 1436, 1804, 1476, 1437, 1438, 1452, 1457, 1439,
     1453, 1454, 1459, 1484]
  , [     1455, 1490, 1485, 1461, 1462, 1505, 1487, 1463, 1821, 1468, 1494, 1508,
     1469, 1470, 1509, 1500, 1471, 1839, 1501, 1502, 1516, 1521, 1503, 1517,
     1518, 1523, 1852, 1519, 1892, 1853, 1525, 1526, 1884, 1855, 1527, 1885,
     1532, 1900, 1905, 1533, 1534, 1902, 1907, 1535, 1903, 2908, 2879, 1909,
     1910, 2556, 2924, 1911, 2557, 1916, 1937, 1938, 1917, 1918, 1939, 1953,
     1919, 2934, 1984, 1941]
  , [     1942, 1956, 1986, 1943, 1957, 1948, 2942, 1988, 1949, 1950, 1964, 1969,
     1951, 1965, 1966, 1971, 1996, 1967, 2002, 1997, 1973, 1974, 2017, 1999,
     1975, 2975, 1980, 2006, 2020, 1981, 1982, 2021, 2012, 1983, 2998, 2013,
     2014, 2028, 2033, 2015, 2029, 2030, 2035, 3006, 2031, 3036, 3007, 2037,
     2038, 3038, 3052, 2039, 3039, 2044, 3054, 3059, 2045, 2046, 3172, 3133,
     2047, 3062, 3164, 3135]
  , [     3063, 3165, 3068, 3180, 3185, 3069, 3070, 3182, 3187, 3071, 3183, 4319,
     4333, 3189, 3190, 4412, 4335, 3191, 3328, 3196, 3217, 3218, 3197, 3198,
     3219, 3233, 3199, 3332, 3264, 3221, 3222, 3236, 3266, 3223, 3237, 3228,
     3340, 3268, 3229, 3230, 3244, 3249, 3231, 3245, 3246, 3251, 3276, 3247,
     3282, 3277, 3253, 3254, 3297, 3279, 3255, 3357, 3260, 3286, 3300, 3261,
     3262, 3301, 3292, 3263]
  , [     3375, 3293, 3294, 3308, 3313, 3295, 3309, 3310, 3315, 3388, 3311, 3428,
     3389, 3317, 3318, 3420, 3391, 3319, 3421, 3324, 3436, 3441, 3325, 3326,
     3438, 3443, 3327, 3439, 4575, 4589, 3445, 3446, 4924, 4591, 3447, 3840,
     3452, 3473, 3474, 3453, 3454, 3475, 3489, 3455, 3844, 3520, 3477, 3478,
     3492, 3522, 3479, 3493, 3484, 3852, 3524, 3485, 3486, 3500, 3505, 3487,
     3501, 3502, 3507, 3532]
  , [     3503, 3538, 3533, 3509, 3510, 3553, 3535, 3511, 3869, 3516, 3542, 3556,
     3517, 3518, 3557, 3548, 3519, 3887, 3549, 3550, 3564, 3569, 3551, 3565,
     3566, 3571, 3900, 3567, 3940, 3901, 3573, 3574, 3932, 3903, 3575, 3933,
     3580, 3948, 3953, 3581, 3582, 3950, 3955, 3583, 3951, 5087, 5101, 3957,
     3958, 5180, 5103, 3959, 5181, 3964, 3985, 3986, 3965, 3966, 3987, 4001,
     3967, 5233, 4032, 3989]
  , [     3990, 4004, 4034, 3991, 4005, 3996, 5237, 4036, 3997, 3998, 4012, 4017,
     3999, 4013, 4014, 4019, 4044, 4015, 4050, 4045, 4021, 4022, 4065, 4047,
     4023, 5314, 4028, 4054, 4068, 4029, 4030, 4069, 4060, 4031, 5297, 4061,
     4062, 4076, 4081, 4063, 4077, 4078, 4083, 5301, 4079, 5345, 5327, 4085,
     4086, 5308, 5334, 4087, 5309, 4092, 5349, 5340, 4093, 4094, 5341, 5342,
     4095, 5361, 5343, 5357]
  , [     5358, 5363, 5436, 5359, 5476, 5437, 5365, 5366, 5468, 5439, 5367, 5469,
     5372, 5484, 5489, 5373, 5374, 5486, 5491, 5375, 5487, 6492, 6463, 5493,
     5494, 6396, 6508, 5495, 5888, 5500, 5521, 5522, 5501, 5502, 5523, 5537,
     5503, 5892, 5568, 5525, 5526, 5540, 5570, 5527, 5541, 5532, 5900, 5572,
     5533, 5534, 5548, 5553, 5535, 5549, 5550, 5555, 5580, 5551, 5586, 5581,
     5557, 5558, 5601, 5583]
  , [     5559, 5917, 5564, 5590, 5604, 5565, 5566, 5605, 5596, 5567, 5935, 5597,
     5598, 5612, 5617, 5599, 5613, 5614, 5619, 5948, 5615, 5988, 5949, 5621,
     5622, 5980, 5951, 5623, 5981, 5628, 5996, 6001, 5629, 5630, 5998, 6003,
     5631, 5999, 7004, 6975, 6005, 6006, 6652, 7020, 6007, 6653, 6012, 6033,
     6034, 6013, 6014, 6035, 6049, 6015, 7030, 6080, 6037, 6038, 6052, 6082,
     6039, 6053, 6044, 7038]
  , [     6084, 6045, 6046, 6060, 6065, 6047, 6061, 6062, 6067, 6092, 6063, 6098,
     6093, 6069, 6070, 6113, 6095, 6071, 7071, 6076, 6102, 6116, 6077, 6078,
     6117, 6108, 6079, 7094, 6109, 6110, 6124, 6129, 6111, 6125, 6126, 6131,
     7102, 6127, 7132, 7103, 6133, 6134, 7134, 7148, 6135, 7135, 6140, 7150,
     7155, 6141, 6142, 7268, 7229, 6143, 7158, 7260, 7231, 7159, 7261, 7164,
     7276, 7281, 7165, 7166]
  , [     7278, 7283, 7167, 7279]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 772,
    maskSum lsU (getMask i) = i + 242 := by decide

theorem M_ok : ∀ i ∈ Finset.range 772,
    maskSum lsU (getMask i) = i + 242 := by
  intro i hi
  have hi' : i < 772 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 242 ≤ n → n ≤ 1013 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 242), ?_⟩
  have h := M_ok (n - 242) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 242 ≤ n → n + 242 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 242 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 242 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (242 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 9, 21}`. -/
def D₁ : Finset ℕ := {3, 4, 9, 21}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 121 / 120 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 601 / 120 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base34921
