import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 19, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 19, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `622` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·316 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 19, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 316

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (19, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (19, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (19, 2), (21, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (3, 8), (9, 4),
   (19, 3), (21, 3), (7, 5), (3, 9), (3, 10),
   (9, 5), (7, 6), (19, 4), (3, 11), (21, 4),
   (3, 12), (9, 6), (7, 7), (3, 13), (19, 5),
   (21, 5), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 937 + 316 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1134, 1119, 1170, 1135, 1139, 1171, 1141, 1173, 1280, 1189, 1142, 1174,
     1148, 1143, 1175, 1149, 1181, 1284, 1197, 1150, 1182, 1228, 1151, 1183,
     1229, 1199, 1203, 1249, 1205, 1234, 1297, 1231, 1206, 1252, 1212, 1207,
     1253, 1213, 1238, 1301, 1244, 1214, 1260, 1245, 1215, 1261, 1265, 1246,
     1309, 1262, 1247, 1329, 1263, 1267, 1326, 1269, 1357, 1327, 1331, 1270,
     1333, 1276, 1271, 1359]
  , [     1277, 1380, 1340, 1335, 1278, 1341, 1366, 1279, 1372, 1342, 1388, 1373,
     1343, 1389, 1393, 1374, 2130, 1390, 1375, 1426, 1391, 1395, 1427, 1397,
     1429, 1792, 1445, 1398, 1430, 1404, 1399, 1431, 1405, 1437, 1796, 1453,
     1406, 1438, 1484, 1407, 1439, 1485, 1455, 1459, 1505, 1461, 1490, 1809,
     1487, 1462, 1508, 1468, 1463, 1509, 1469, 1494, 1813, 1500, 1470, 1516,
     1501, 1471, 1517, 1521]
  , [     1502, 1821, 1518, 1503, 1841, 1519, 1523, 1838, 1525, 1869, 1839, 1843,
     1526, 1845, 1532, 1527, 1871, 1533, 1892, 1852, 1847, 1534, 1853, 1878,
     1535, 1884, 1854, 1900, 1885, 1855, 1901, 1905, 1886, 2300, 1902, 1887,
     1938, 1903, 1907, 1939, 1909, 1941, 2390, 1957, 1910, 1942, 1916, 1911,
     1943, 1917, 1949, 2398, 1965, 1918, 1950, 1996, 1919, 1951, 1997, 1967,
     1971, 2017, 1973, 2002]
  , [     2454, 1999, 1974, 2020, 1980, 1975, 2021, 1981, 2006, 2462, 2012, 1982,
     2028, 2013, 1983, 2029, 2033, 2014, 2514, 2030, 2015, 2486, 2031, 2035,
     2487, 2037, 2493, 2518, 2837, 2038, 2494, 2044, 2039, 2495, 2045, 2545,
     2526, 2845, 2046, 2527, 2865, 2047, 2547, 2862, 2549, 2893, 2863, 2867,
     2550, 2869, 2556, 2551, 2895, 2557, 2916, 2876, 2871, 2558, 2877, 2902,
     2559, 2908, 2878, 2924]
  , [     2909, 2879, 2925, 2929, 2910, 4599, 2926, 2911, 2962, 2927, 2931, 2963,
     2933, 2965, 3072, 2981, 2934, 2966, 2940, 2935, 2967, 2941, 2973, 3076,
     2989, 2942, 2974, 3020, 2943, 2975, 3021, 2991, 2995, 3041, 2997, 3026,
     3089, 3023, 2998, 3044, 3004, 2999, 3045, 3005, 3030, 3093, 3036, 3006,
     3052, 3037, 3007, 3053, 3057, 3038, 3101, 3054, 3039, 3121, 3055, 3059,
     3118, 3061, 3149, 3119]
  , [     3123, 3062, 3125, 3068, 3063, 3151, 3069, 3172, 3132, 3127, 3070, 3133,
     3158, 3071, 3164, 3134, 3180, 3165, 3135, 3181, 3185, 3166, 5111, 3182,
     3167, 3218, 3183, 3187, 3219, 3189, 3221, 3328, 3237, 3190, 3222, 3196,
     3191, 3223, 3197, 3229, 3332, 3245, 3198, 3230, 3276, 3199, 3231, 3277,
     3247, 3251, 3297, 3253, 3282, 3345, 3279, 3254, 3300, 3260, 3255, 3301,
     3261, 3286, 3349, 3292]
  , [     3262, 3308, 3293, 3263, 3309, 3313, 3294, 3357, 3310, 3295, 3377, 3311,
     3315, 3374, 3317, 3405, 3375, 3379, 3318, 3381, 3324, 3319, 3407, 3325,
     3428, 3388, 3383, 3326, 3389, 3414, 3327, 3420, 3390, 3436, 3421, 3391,
     3437, 3441, 3422, 5367, 3438, 3423, 3474, 3439, 3443, 3475, 3445, 3477,
     3840, 3493, 3446, 3478, 3452, 3447, 3479, 3453, 3485, 3844, 3501, 3454,
     3486, 3532, 3455, 3487]
  , [     3533, 3503, 3507, 3553, 3509, 3538, 3857, 3535, 3510, 3556, 3516, 3511,
     3557, 3517, 3542, 3861, 3548, 3518, 3564, 3549, 3519, 3565, 3569, 3550,
     3869, 3566, 3551, 3889, 3567, 3571, 3886, 3573, 3917, 3887, 3891, 3574,
     3893, 3580, 3575, 3919, 3581, 3940, 3900, 3895, 3582, 3901, 3926, 3583,
     3932, 3902, 3948, 3933, 3903, 3949, 3953, 3934, 5623, 3950, 3935, 3986,
     3951, 3955, 3987, 3957]
  , [     3989, 5631, 4005, 3958, 3990, 3964, 3959, 3991, 3965, 3997, 6396, 4013,
     3966, 3998, 4044, 3967, 3999, 4045, 4015, 4019, 4065, 4021, 4050, 6012,
     4047, 4022, 4068, 4028, 4023, 4069, 4029, 4054, 6092, 4060, 4030, 4076,
     4061, 4031, 4077, 4081, 4062, 6550, 4078, 4063, 6116, 4079, 4083, 6117,
     4085, 6102, 6558, 6108, 4086, 6124, 4092, 4087, 6125, 4093, 6110, 6610,
     6126, 4094, 6582, 6127]
  , [     4095, 6583, 6133, 6589, 6614, 6933, 6134, 6590, 6140, 6135, 6591, 6141,
     6641, 6622, 6941, 6142, 6623, 6961, 6143, 6643, 6958, 6645, 6989, 6959,
     6963, 6646, 6965, 6652, 6647, 6991, 6653, 7012, 6972, 6967, 6654, 6973,
     6998, 6655, 7004, 6974, 7020, 7005, 6975, 7021, 7025, 7006]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 622,
    maskSum lsU (getMask i) = i + 316 := by decide

theorem M_ok : ∀ i ∈ Finset.range 622,
    maskSum lsU (getMask i) = i + 316 := by
  intro i hi
  have hi' : i < 622 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 316 ≤ n → n ≤ 937 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 316), ?_⟩
  have h := M_ok (n - 316) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 316 ≤ n → n + 316 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 316 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 316 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (316 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791921
