import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `570` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·267 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 267

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (16, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (16, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (17, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (8, 4), (16, 3), (17, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (3, 10),
   (9, 5), (16, 4), (17, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (16, 5), (17, 5), (3, 13),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 836 + 267 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     946, 926, 942, 947, 927, 943, 967, 973, 2065, 950, 956, 980,
     951, 957, 981, 975, 2067, 1074, 958, 982, 988, 959, 983, 989,
     1005, 2071, 1078, 1010, 990, 1006, 1011, 991, 1007, 2099, 2079, 1086,
     1014, 1020, 1087, 1015, 1021, 1133, 2103, 1153, 1138, 1022, 1134, 1139,
     1023, 1135, 2140, 1155, 1157, 1142, 1148, 4118, 1143, 1149, 1164, 1169,
     1159, 1165, 1150, 4146]
  , [     1170, 1151, 1166, 1171, 1173, 1167, 1217, 2188, 2193, 1174, 1180, 1196,
     1175, 1181, 1197, 1221, 2195, 1202, 1182, 1198, 1203, 1183, 1199, 1223,
     1229, 2199, 1206, 1212, 1236, 1207, 1213, 1237, 1231, 2227, 1330, 1214,
     1238, 1244, 1215, 1239, 1245, 1261, 2231, 1334, 1266, 1246, 1262, 1267,
     1247, 1263, 2268, 2239, 1342, 1270, 1276, 1343, 1271, 1277, 1389, 2286,
     1409, 1394, 1278, 1390]
  , [     1395, 1279, 1391, 2300, 1411, 1413, 1398, 1404, 4278, 1399, 1405, 1420,
     1425, 1415, 1421, 1406, 4402, 1426, 1407, 1422, 1427, 1429, 1423, 1473,
     2444, 2449, 1430, 1436, 1452, 1431, 1437, 1453, 1477, 2451, 1458, 1438,
     1454, 1459, 1439, 1455, 1479, 1485, 2455, 1462, 1468, 1492, 1463, 1469,
     1493, 1487, 2483, 1842, 1470, 1494, 1500, 1471, 1495, 1501, 1517, 2487,
     1846, 1522, 1502, 1518]
  , [     1523, 1503, 1519, 2524, 2495, 1854, 1526, 1532, 1855, 1527, 1533, 1901,
     2542, 1921, 1906, 1534, 1902, 1907, 1535, 1903, 2556, 1923, 1925, 1910,
     1916, 4534, 1911, 1917, 1932, 1937, 1927, 1933, 1918, 4914, 1938, 1919,
     1934, 1939, 1941, 1935, 1985, 2956, 2961, 1942, 1948, 1964, 1943, 1949,
     1965, 1989, 2963, 1970, 1950, 1966, 1971, 1951, 1967, 1991, 1997, 2967,
     1974, 1980, 2004, 1975]
  , [     1981, 2005, 1999, 2995, 2975, 1982, 2006, 2012, 1983, 2007, 2013, 2029,
     2999, 3005, 2034, 2014, 2030, 2035, 2015, 2031, 3036, 3007, 3031, 2038,
     2044, 5014, 2039, 2045, 3038, 3054, 3059, 3039, 2046, 5042, 5022, 2047,
     3062, 3068, 3135, 3063, 3069, 3181, 5046, 3201, 3186, 3070, 3182, 3187,
     3071, 3183, 5170, 3203, 3205, 3190, 3196, 5079, 3191, 3197, 3212, 3217,
     3207, 3213, 3198, 5107]
  , [     3218, 3199, 3214, 3219, 3221, 3215, 3265, 5183, 5111, 3222, 3228, 3244,
     3223, 3229, 3245, 3269, 5235, 3250, 3230, 3246, 3251, 3231, 3247, 3271,
     3277, 5239, 3254, 3260, 3284, 3255, 3261, 3285, 3279, 5266, 3378, 3262,
     3286, 3292, 3263, 3287, 3293, 3309, 5270, 3382, 3314, 3294, 3310, 3315,
     3295, 3311, 5298, 5278, 3390, 3318, 3324, 3391, 3319, 3325, 3437, 5302,
     3457, 3442, 3326, 3438]
  , [     3443, 3327, 3439, 5426, 3459, 3461, 3446, 3452, 5335, 3447, 3453, 3468,
     3473, 3463, 3469, 3454, 5363, 3474, 3455, 3470, 3475, 3477, 3471, 3521,
     5439, 5367, 3478, 3484, 3500, 3479, 3485, 3501, 3525, 5491, 3506, 3486,
     3502, 3507, 3487, 3503, 3527, 3533, 5495, 3510, 3516, 3540, 3511, 3517,
     3541, 3535, 5522, 3890, 3518, 3542, 3548, 3519, 3543, 3549, 3565, 5526,
     3894, 3570, 3550, 3566]
  , [     3571, 3551, 3567, 5554, 5534, 3902, 3574, 3580, 3903, 3575, 3581, 3949,
     5558, 3969, 3954, 3582, 3950, 3955, 3583, 3951, 5938, 3971, 3973, 3958,
     3964, 5591, 3959, 3965, 3980, 3985, 3975, 3981, 3966, 5619, 3986, 3967,
     3982, 3987, 3989, 3983, 4033, 5951, 5623, 3990, 3996, 4012, 3991, 3997,
     4013, 4037, 6003, 4018, 3998, 4014, 4019, 3999, 4015, 4039, 4045, 6007,
     4022, 4028, 4052, 4023]
  , [     4029, 4053, 4047, 6034, 6015, 4030, 4054, 4060, 4031, 4055, 4061, 4077,
     6038, 6044, 4082, 4062, 4078, 4083, 4063, 4079, 6066, 6046, 6062, 4086,
     4092, 6063, 4087, 4093, 7063, 6070, 6076, 6100, 4094, 6077, 6101, 4095,
     7091, 7071, 6078, 6102, 6108, 6079, 6103, 6109, 6125, 7095, 7101, 6130,
     6110, 6126, 6131, 6111, 6127, 7132, 7103, 7127, 6134, 6140]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 570,
    maskSum lsU (getMask i) = i + 267 := by decide

theorem M_ok : ∀ i ∈ Finset.range 570,
    maskSum lsU (getMask i) = i + 267 := by
  intro i hi
  have hi' : i < 570 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 267 ≤ n → n ≤ 836 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3891617
