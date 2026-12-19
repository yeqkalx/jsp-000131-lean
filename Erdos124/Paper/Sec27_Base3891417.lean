import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 14, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 14, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `522` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·260 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891417

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 14, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 260

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (17, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (14, 3), (8, 4), (17, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (14, 4),
   (3, 10), (9, 5), (17, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (14, 5), (17, 5), (3, 13),
   (8, 7), (3, 14), (9, 7), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 781 + 260 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     919, 925, 964, 935, 941, 946, 926, 976, 947, 927, 966, 972,
     943, 967, 950, 956, 980, 951, 957, 974, 1150, 995, 975, 958,
     982, 988, 959, 983, 989, 1167, 999, 1005, 1010, 990, 1175, 1011,
     991, 1191, 1197, 1007, 1182, 1014, 1020, 1183, 1015, 1021, 1199, 1223,
     1206, 1212, 1022, 1207, 1213, 1023, 1319, 1251, 1231, 1214, 1238, 1244,
     1215, 1239, 1245, 1327]
  , [     1255, 1261, 1266, 1246, 1335, 1267, 1247, 4147, 1379, 1263, 1342, 1270,
     1276, 1343, 1271, 1277, 4151, 1383, 1389, 1394, 1278, 2221, 1395, 1279,
     2256, 1410, 1391, 2246, 1398, 1404, 2247, 1399, 1405, 2260, 1414, 1420,
     2254, 1406, 1421, 1426, 1407, 2262, 1427, 1422, 1472, 1443, 1423, 1473,
     1430, 1436, 2270, 1431, 1437, 1476, 1447, 1453, 1458, 1438, 1488, 1459,
     1439, 1478, 1484, 1455]
  , [     1479, 1462, 1468, 1492, 1463, 1469, 1486, 1831, 1507, 1487, 1470, 1494,
     1500, 1471, 1495, 1501, 1839, 1511, 1517, 1522, 1502, 1847, 1523, 1503,
     4316, 1891, 1519, 1854, 1526, 1532, 1855, 1527, 1533, 4407, 1895, 1901,
     1906, 1534, 2477, 1907, 1535, 2512, 1922, 1903, 2502, 1910, 1916, 2503,
     1911, 1917, 2516, 1926, 1932, 2510, 1918, 1933, 1938, 1919, 2518, 1939,
     1934, 1984, 1955, 1935]
  , [     1985, 1942, 1948, 2526, 1943, 1949, 1988, 1959, 1965, 1970, 1950, 2000,
     1971, 1951, 1990, 1996, 1967, 1991, 1974, 1980, 2004, 1975, 1981, 1998,
     3111, 2019, 1999, 1982, 2006, 2012, 1983, 2007, 2013, 3119, 2023, 2029,
     2034, 2014, 2957, 2035, 2015, 4572, 2963, 2031, 3008, 2038, 2044, 3009,
     2039, 2045, 4919, 2967, 2973, 3012, 2046, 2989, 2994, 2047, 3024, 2995,
     2975, 3014, 3020, 2991]
  , [     3015, 2998, 3004, 3028, 2999, 3005, 3022, 3198, 3043, 3023, 3006, 3030,
     3036, 3007, 3031, 3037, 3215, 3047, 3053, 3058, 3038, 3223, 3059, 3039,
     3239, 3245, 3055, 3230, 3062, 3068, 3231, 3063, 3069, 3247, 3271, 3254,
     3260, 3070, 3255, 3261, 3071, 3367, 3299, 3279, 3262, 3286, 3292, 3263,
     3287, 3293, 3375, 3303, 3309, 3314, 3294, 3383, 3315, 3295, 5084, 3427,
     3311, 3390, 3318, 3324]
  , [     3391, 3319, 3325, 5271, 3431, 3437, 3442, 3326, 5103, 3443, 3327, 5116,
     3458, 3439, 5117, 3446, 3452, 5302, 3447, 3453, 5303, 3462, 3468, 5415,
     3454, 3469, 3474, 3455, 5340, 3475, 3470, 3520, 3491, 3471, 3521, 3478,
     3484, 5431, 3479, 3485, 3524, 3495, 3501, 3506, 3486, 3536, 3507, 3487,
     3526, 3532, 3503, 3527, 3510, 3516, 3540, 3511, 3517, 3534, 3879, 3555,
     3535, 3518, 3542, 3548]
  , [     3519, 3543, 3549, 3887, 3559, 3565, 3570, 3550, 3895, 3571, 3551, 5523,
     3939, 3567, 3902, 3574, 3580, 3903, 3575, 3581, 5527, 3943, 3949, 3954,
     3582, 5554, 3955, 3583, 5555, 3970, 3951, 5580, 3958, 3964, 5558, 3959,
     3965, 5559, 3974, 3980, 5927, 3966, 3981, 3986, 3967, 5596, 3987, 3982,
     4032, 4003, 3983, 4033, 3990, 3996, 5943, 3991, 3997, 4036, 4007, 4013,
     4018, 3998, 4048, 4019]
  , [     3999, 4038, 4044, 4015, 4039, 4022, 4028, 4052, 4023, 4029, 4046, 6018,
     4067, 4047, 4030, 4054, 4060, 4031, 4055, 4061, 6022, 4071, 4077, 4082,
     4062, 6034, 4083, 4063, 6035, 6030, 4079, 6051, 4086, 4092, 6038, 4087,
     4093, 6039, 6045, 6084, 6055, 4094, 6066, 6046, 4095, 6067, 6047, 6086,
     6092, 6063, 6087, 6070, 6076, 6100, 6071, 6077, 6094, 7207, 6115, 6095,
     6078, 6102, 6108, 6079]
  , [     6103, 6109, 7215, 6119, 6125, 6130, 6110, 7053, 6131, 6111]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 522,
    maskSum lsU (getMask i) = i + 260 := by decide

theorem M_ok : ∀ i ∈ Finset.range 522,
    maskSum lsU (getMask i) = i + 260 := by
  intro i hi
  have hi' : i < 522 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 260 ≤ n → n ≤ 781 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 260), ?_⟩
  have h := M_ok (n - 260) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 260 ≤ n → n + 260 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 260 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 260 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (260 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891417
