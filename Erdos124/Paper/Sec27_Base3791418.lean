import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `642` entries for the `13` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·210 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791418

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 210

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (18, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (18, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (14, 5), (7, 7), (3, 13),
   (18, 5), (3, 14), (9, 7), (7, 8), (14, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 851 + 210 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     509, 896, 828, 823, 510, 829, 868, 511, 898, 830, 900, 860,
     831, 870, 861, 876, 871, 902, 862, 908, 884, 863, 878, 885,
     916, 879, 910, 886, 932, 892, 887, 918, 893, 924, 919, 934,
     894, 940, 935, 895, 926, 1103, 948, 927, 942, 949, 972, 943,
     1117, 950, 1127, 956, 951, 974, 957, 996, 975, 1141, 958, 1135,
     988, 959, 998, 989]
  , [     1004, 999, 1149, 990, 1175, 1012, 991, 1006, 1013, 1151, 1007, 2079,
     1014, 1183, 1020, 1015, 1228, 1021, 2176, 1206, 1297, 1022, 1207, 1230,
     1023, 1252, 1231, 1299, 1214, 1301, 1244, 1215, 1254, 1245, 1260, 1255,
     1303, 1246, 1309, 1268, 1247, 1262, 1269, 2190, 1263, 1311, 1270, 1333,
     1276, 1271, 2204, 1277, 1408, 1340, 1335, 1278, 1341, 1380, 1279, 1410,
     1342, 1412, 1372, 1343]
  , [     1382, 1373, 1388, 1383, 1414, 1374, 1420, 1396, 1375, 1390, 1397, 1428,
     1391, 1422, 1398, 1444, 1404, 1399, 1430, 1405, 1436, 1431, 1446, 1406,
     1452, 1447, 1407, 1438, 2335, 1460, 1439, 1454, 1461, 1484, 1455, 2432,
     1462, 1809, 1468, 1463, 1486, 1469, 1508, 1487, 1811, 1470, 1813, 1500,
     1471, 1510, 1501, 1516, 1511, 1815, 1502, 1821, 1524, 1503, 1518, 1525,
     2446, 1519, 1823, 1526]
  , [     1845, 1532, 1527, 2460, 1533, 1920, 1852, 1847, 1534, 1853, 1892, 1535,
     1922, 1854, 1924, 1884, 1855, 1894, 1885, 1900, 1895, 1926, 1886, 1932,
     1908, 1887, 1902, 1909, 1940, 1903, 1934, 1910, 1956, 1916, 1911, 1942,
     1917, 1948, 1943, 1958, 1918, 1964, 1959, 1919, 1950, 2847, 1972, 1951,
     1966, 1973, 1996, 1967, 2944, 1974, 2871, 1980, 1975, 1998, 1981, 2020,
     1999, 2948, 1982, 2879]
  , [     2012, 1983, 2022, 2013, 2028, 2023, 2956, 2014, 2911, 2036, 2015, 2030,
     2037, 2958, 2031, 2980, 2038, 2935, 2044, 2039, 2972, 2045, 2982, 2942,
     2988, 2046, 2943, 2974, 2047, 2996, 2975, 2990, 2997, 3020, 2991, 3165,
     2998, 3175, 3004, 2999, 3022, 3005, 3044, 3023, 3189, 3006, 3183, 3036,
     3007, 3046, 3037, 3052, 3047, 3197, 3038, 3223, 3060, 3039, 3054, 3061,
     3199, 3055, 4895, 3062]
  , [     3231, 3068, 3063, 3276, 3069, 4992, 3254, 3345, 3070, 3255, 3278, 3071,
     3300, 3279, 3347, 3262, 3349, 3292, 3263, 3302, 3293, 3308, 3303, 3351,
     3294, 3357, 3316, 3295, 3310, 3317, 5006, 3311, 3359, 3318, 3381, 3324,
     3319, 5020, 3325, 3456, 3388, 3383, 3326, 3389, 3428, 3327, 3458, 3390,
     3460, 3420, 3391, 3430, 3421, 3436, 3431, 3462, 3422, 3468, 3444, 3423,
     3438, 3445, 3476, 3439]
  , [     3470, 3446, 3492, 3452, 3447, 3478, 3453, 3484, 3479, 3494, 3454, 3500,
     3495, 3455, 3486, 6175, 3508, 3487, 3502, 3509, 3532, 3503, 6272, 3510,
     3857, 3516, 3511, 3534, 3517, 3556, 3535, 3859, 3518, 3861, 3548, 3519,
     3558, 3549, 3564, 3559, 3863, 3550, 3869, 3572, 3551, 3566, 3573, 6286,
     3567, 3871, 3574, 3893, 3580, 3575, 6300, 3581, 3968, 3900, 3895, 3582,
     3901, 3940, 3583, 3970]
  , [     3902, 3972, 3932, 3903, 3942, 3933, 3948, 3943, 3974, 3934, 3980, 3956,
     3935, 3950, 3957, 3988, 3951, 3982, 3958, 4004, 3964, 3959, 3990, 3965,
     3996, 3991, 4006, 3966, 4012, 4007, 3967, 3998, 6431, 4020, 3999, 4014,
     4021, 4044, 4015, 6528, 4022, 5905, 4028, 4023, 4046, 4029, 4068, 4047,
     5907, 4030, 5909, 4060, 4031, 4070, 4061, 4076, 4071, 5911, 4062, 5917,
     4084, 4063, 4078, 4085]
  , [     6542, 4079, 5919, 4086, 5941, 4092, 4087, 6556, 4093, 6016, 5948, 5943,
     4094, 5949, 5988, 4095, 6018, 5950, 6020, 5980, 5951, 5990, 5981, 5996,
     5991, 6022, 5982, 6028, 6004, 5983, 5998, 6005, 6036, 5999, 6030, 6006,
     6052, 6012, 6007, 6038, 6013, 6044, 6039, 6054, 6014, 6060, 6055, 6015,
     6046, 6943, 6068, 6047, 6062, 6069, 6092, 6063, 7040, 6070, 6967, 6076,
     6071, 6094, 6077, 6116]
  , [     6095, 7044, 6078, 6975, 6108, 6079, 6118, 6109, 6124, 6119, 7052, 6110,
     7007, 6132, 6111, 6126, 6133, 7054, 6127, 7076, 6134, 7031, 6140, 6135,
     7068, 6141, 7078, 7038, 7084, 6142, 7039, 7070, 6143, 7092, 7071, 7086,
     7093, 7116, 7087, 7261, 7094, 7271, 7100, 7095, 7118, 7101, 7140, 7119,
     7285, 7102, 7279, 7132, 7103, 7142, 7133, 7148, 7143, 7293, 7134, 7319,
     7156, 7135, 7150, 7157]
  , [     7295, 7151]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 642,
    maskSum lsU (getMask i) = i + 210 := by decide

theorem M_ok : ∀ i ∈ Finset.range 642,
    maskSum lsU (getMask i) = i + 210 := by
  intro i hi
  have hi' : i < 642 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 210 ≤ n → n ≤ 851 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 210), ?_⟩
  have h := M_ok (n - 210) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 210 ≤ n → n + 210 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 210 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 210 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (210 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791418
