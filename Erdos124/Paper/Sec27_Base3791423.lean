import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `652` entries for the `13` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·217 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791423

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 217

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (7, 3), (23, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (3, 8),
   (9, 4), (23, 3), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (23, 4),
   (3, 12), (9, 6), (14, 5), (7, 7), (3, 13),
   (3, 14), (9, 7), (7, 8), (23, 5), (14, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 868 + 217 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     828, 823, 510, 829, 860, 511, 901, 830, 912, 880, 831, 862,
     881, 876, 863, 909, 877, 916, 884, 883, 878, 885, 911, 879,
     918, 886, 924, 892, 887, 925, 893, 944, 1078, 926, 894, 940,
     927, 895, 941, 972, 948, 947, 942, 949, 980, 943, 974, 950,
     1119, 956, 951, 982, 957, 988, 983, 1141, 958, 1135, 1008, 959,
     990, 1009, 1004, 991]
  , [     1149, 1005, 2097, 1012, 1011, 1006, 1013, 1151, 1007, 1228, 1014, 1203,
     1020, 1015, 1236, 1021, 1230, 1206, 2103, 1022, 1207, 1238, 1023, 1244,
     1239, 2192, 1214, 2111, 1264, 1215, 1246, 1265, 1260, 1247, 2196, 1261,
     1329, 1268, 1267, 1262, 1269, 1356, 1263, 1331, 1270, 1333, 1276, 1271,
     1358, 1277, 2206, 1340, 1335, 1278, 1341, 1372, 1279, 1413, 1342, 1424,
     1392, 1343, 1374, 1393]
  , [     1388, 1375, 1421, 1389, 1428, 1396, 1395, 1390, 1397, 1423, 1391, 1430,
     1398, 1436, 1404, 1399, 1437, 1405, 1456, 2353, 1438, 1406, 1452, 1439,
     1407, 1453, 1484, 1460, 1459, 1454, 1461, 1492, 1455, 1486, 1462, 2359,
     1468, 1463, 1494, 1469, 1500, 1495, 2448, 1470, 2367, 1520, 1471, 1502,
     1521, 1516, 1503, 2452, 1517, 1841, 1524, 1523, 1518, 1525, 1868, 1519,
     1843, 1526, 1845, 1532]
  , [     1527, 1870, 1533, 2462, 1852, 1847, 1534, 1853, 1884, 1535, 1925, 1854,
     1936, 1904, 1855, 1886, 1905, 1900, 1887, 1933, 1901, 1940, 1908, 1907,
     1902, 1909, 1935, 1903, 1942, 1910, 1948, 1916, 1911, 1949, 1917, 1968,
     2865, 1950, 1918, 1964, 1951, 1919, 1965, 1996, 1972, 1971, 1966, 1973,
     2004, 1967, 1998, 1974, 2871, 1980, 1975, 2006, 1981, 2012, 2007, 2960,
     1982, 2879, 2032, 1983]
  , [     2014, 2033, 2028, 2015, 2964, 2029, 2931, 2036, 2035, 2030, 2037, 2966,
     2031, 2972, 2038, 2935, 2044, 2039, 2992, 2045, 2974, 2942, 2988, 2046,
     2943, 2989, 2047, 2996, 2995, 2990, 2997, 3028, 2991, 3022, 2998, 3167,
     3004, 2999, 3030, 3005, 3036, 3031, 3189, 3006, 3183, 3056, 3007, 3038,
     3057, 3052, 3039, 3197, 3053, 4534, 3060, 3059, 3054, 3061, 3199, 3055,
     3276, 3062, 3251, 3068]
  , [     3063, 3284, 3069, 3278, 3254, 4575, 3070, 3255, 3286, 3071, 3292, 3287,
     4597, 3262, 4591, 3312, 3263, 3294, 3313, 3308, 3295, 4605, 3309, 3377,
     3316, 3315, 3310, 3317, 3404, 3311, 3379, 3318, 3381, 3324, 3319, 3406,
     3325, 4959, 3388, 3383, 3326, 3389, 3420, 3327, 3461, 3390, 3472, 3440,
     3391, 3422, 3441, 3436, 3423, 3469, 3437, 3476, 3444, 3443, 3438, 3445,
     3471, 3439, 3478, 3446]
  , [     3484, 3452, 3447, 3485, 3453, 3504, 5046, 3486, 3454, 3500, 3487, 3455,
     3501, 3532, 3508, 3507, 3502, 3509, 3540, 3503, 3534, 3510, 5087, 3516,
     3511, 3542, 3517, 3548, 3543, 5109, 3518, 5103, 3568, 3519, 3550, 3569,
     3564, 3551, 5117, 3565, 3889, 3572, 3571, 3566, 3573, 3916, 3567, 3891,
     3574, 3893, 3580, 3575, 3918, 3581, 5361, 3900, 3895, 3582, 3901, 3932,
     3583, 3973, 3902, 3984]
  , [     3952, 3903, 3934, 3953, 3948, 3935, 3981, 3949, 3988, 3956, 3955, 3950,
     3957, 3983, 3951, 3990, 3958, 3996, 3964, 3959, 3997, 3965, 4016, 5484,
     3998, 3966, 4012, 3999, 3967, 4013, 4044, 4020, 4019, 4014, 4021, 4052,
     4015, 4046, 4022, 5533, 4028, 4023, 4054, 4029, 4060, 4055, 5535, 4030,
     5549, 4080, 4031, 4062, 4081, 4076, 4063, 5551, 4077, 5558, 4084, 4083,
     4078, 4085, 5565, 4079]
  , [     5591, 4086, 5566, 4092, 4087, 5567, 4093, 5617, 5612, 5599, 4094, 5613,
     5937, 4095, 5619, 5614, 5621, 5964, 5615, 5939, 5622, 5941, 5628, 5623,
     5966, 5629, 6558, 5948, 5943, 5630, 5949, 5980, 5631, 6021, 5950, 6032,
     6000, 5951, 5982, 6001, 5996, 5983, 6029, 5997, 6036, 6004, 6003, 5998,
     6005, 6031, 5999, 6038, 6006, 6044, 6012, 6007, 6045, 6013, 6064, 6961,
     6046, 6014, 6060, 6047]
  , [     6015, 6061, 6092, 6068, 6067, 6062, 6069, 6100, 6063, 6094, 6070, 6967,
     6076, 6071, 6102, 6077, 6108, 6103, 7056, 6078, 6975, 6128, 6079, 6110,
     6129, 6124, 6111, 7060, 6125, 7027, 6132, 6131, 6126, 6133, 7062, 6127,
     7068, 6134, 7031, 6140, 6135, 7088, 6141, 7070, 7038, 7084, 6142, 7039,
     7085, 6143, 7092, 7091, 7086, 7093, 7124, 7087, 7118, 7094, 7263, 7100,
     7095, 7126, 7101, 7132]
  , [     7127, 7285, 7102, 7279, 7152, 7103, 7134, 7153, 7148, 7135, 7293, 7149]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 652,
    maskSum lsU (getMask i) = i + 217 := by decide

theorem M_ok : ∀ i ∈ Finset.range 652,
    maskSum lsU (getMask i) = i + 217 := by
  intro i hi
  have hi' : i < 652 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 217 ≤ n → n ≤ 868 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 217), ?_⟩
  have h := M_ok (n - 217) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 217 ≤ n → n + 217 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 217 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 217 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (217 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791423
