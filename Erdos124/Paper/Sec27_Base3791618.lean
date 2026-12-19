import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 16, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 16, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `516` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·304 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 16, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 304

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (18, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (16, 3), (18, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (3, 10),
   (9, 5), (16, 4), (18, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (7, 7), (16, 5), (3, 13),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 819 + 304 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1116, 1087, 1132, 1117, 1158, 1133, 1164, 1118, 2178, 1134, 1119, 1170,
     1135, 1166, 1171, 1188, 1142, 2182, 1148, 1143, 1174, 1149, 1180, 1175,
     1196, 1150, 2190, 1197, 1151, 1182, 1283, 1198, 1183, 1228, 1199, 2204,
     1229, 2220, 1206, 1287, 1212, 1207, 1252, 1213, 2222, 1253, 1299, 1214,
     1295, 1244, 1215, 1260, 1245, 2236, 1261, 1303, 1246, 1309, 1262, 1247,
     2238, 1263, 2268, 1326]
  , [     1311, 1270, 1327, 1276, 1271, 1408, 1277, 2286, 1340, 1335, 1278, 1341,
     1410, 1279, 1412, 1342, 2300, 1372, 1343, 1388, 1373, 1414, 1389, 1420,
     1374, 2434, 1390, 1375, 1426, 1391, 1422, 1427, 1444, 1398, 2438, 1404,
     1399, 1430, 1405, 1436, 1431, 1452, 1406, 2446, 1453, 1407, 1438, 1795,
     1454, 1439, 1484, 1455, 2460, 1485, 2476, 1462, 1799, 1468, 1463, 1508,
     1469, 2478, 1509, 1811]
  , [     1470, 1807, 1500, 1471, 1516, 1501, 2492, 1517, 1815, 1502, 1821, 1518,
     1503, 2494, 1519, 2524, 1838, 1823, 1526, 1839, 1532, 1527, 1920, 1533,
     2542, 1852, 1847, 1534, 1853, 1922, 1535, 1924, 1854, 2556, 1884, 1855,
     1900, 1885, 1926, 1901, 1932, 1886, 2946, 1902, 1887, 1938, 1903, 1934,
     1939, 1956, 1910, 2950, 1916, 1911, 1942, 1917, 1948, 1943, 1964, 1918,
     2958, 1965, 1919, 1950]
  , [     4867, 1966, 1951, 1996, 1967, 2972, 1997, 2988, 1974, 4871, 1980, 1975,
     2020, 1981, 2990, 2021, 3020, 1982, 4879, 2012, 1983, 2028, 2013, 3004,
     2029, 3044, 2014, 4893, 2030, 2015, 3006, 2031, 3036, 3007, 3052, 2038,
     4911, 2044, 2039, 3038, 2045, 3054, 3039, 4919, 2046, 4925, 3118, 2047,
     3062, 3119, 3068, 3063, 3200, 3069, 4957, 3132, 3127, 3070, 3133, 3202,
     3071, 3204, 3134, 4975]
  , [     3164, 3135, 3180, 3165, 3206, 3181, 3212, 3166, 4989, 3182, 3167, 3218,
     3183, 3214, 3219, 3236, 3190, 5123, 3196, 3191, 3222, 3197, 3228, 3223,
     3244, 3198, 5127, 3245, 3199, 3230, 3331, 3246, 3231, 3276, 3247, 5135,
     3277, 5055, 3254, 3335, 3260, 3255, 3300, 3261, 5149, 3301, 3347, 3262,
     3343, 3292, 3263, 3308, 3293, 5167, 3309, 3351, 3294, 3357, 3310, 3295,
     5175, 3311, 5181, 3374]
  , [     3359, 3318, 3375, 3324, 3319, 3456, 3325, 5213, 3388, 3383, 3326, 3389,
     3458, 3327, 3460, 3390, 5231, 3420, 3391, 3436, 3421, 3462, 3437, 3468,
     3422, 5245, 3438, 3423, 3474, 3439, 3470, 3475, 3492, 3446, 5379, 3452,
     3447, 3478, 3453, 3484, 3479, 3500, 3454, 5383, 3501, 3455, 3486, 3843,
     3502, 3487, 3532, 3503, 5391, 3533, 5311, 3510, 3847, 3516, 3511, 3556,
     3517, 5405, 3557, 3859]
  , [     3518, 3855, 3548, 3519, 3564, 3549, 5423, 3565, 3863, 3550, 3869, 3566,
     3551, 5431, 3567, 5437, 3886, 3871, 3574, 3887, 3580, 3575, 3968, 3581,
     5469, 3900, 3895, 3582, 3901, 3970, 3583, 3972, 3902, 5487, 3932, 3903,
     3948, 3933, 3974, 3949, 3980, 3934, 5501, 3950, 3935, 3986, 3951, 3982,
     3987, 4004, 3958, 5891, 3964, 3959, 3990, 3965, 3996, 3991, 4012, 3966,
     5895, 4013, 3967, 3998]
  , [     5565, 4014, 3999, 4044, 4015, 5903, 4045, 5567, 4022, 5597, 4028, 4023,
     4068, 4029, 5917, 4069, 5599, 4030, 5615, 4060, 4031, 4076, 4061, 5935,
     4077, 5623, 4062, 5629, 4078, 4063, 5943, 4079, 5949, 6018, 5631, 4086,
     5950, 4092, 4087, 5951, 4093, 5981, 6022, 5997, 4094, 5982, 7042, 4095,
     5983, 6034, 5999, 6030, 6035, 6052, 6006, 7046, 6012, 6007, 6038, 6013,
     6044, 6039, 6060, 6014]
  , [     7054, 6061, 6015, 6046]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 516,
    maskSum lsU (getMask i) = i + 304 := by decide

theorem M_ok : ∀ i ∈ Finset.range 516,
    maskSum lsU (getMask i) = i + 304 := by
  intro i hi
  have hi' : i < 516 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 304 ≤ n → n ≤ 819 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 304), ?_⟩
  have h := M_ok (n - 304) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 304 ≤ n → n + 304 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 304 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 304 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (304 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791618
