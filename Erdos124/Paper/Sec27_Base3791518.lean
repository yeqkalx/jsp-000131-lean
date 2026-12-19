import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `642` entries for the `13` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·225 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 225

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (15, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (15, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (15, 3), (18, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (15, 4),
   (3, 10), (9, 5), (18, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (15, 5), (7, 7), (3, 13),
   (18, 5), (3, 14), (9, 7), (7, 8), (15, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 866 + 225 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     861, 871, 902, 877, 862, 903, 884, 863, 914, 885, 879, 910,
     1029, 886, 911, 892, 887, 918, 893, 924, 919, 1037, 894, 935,
     1044, 895, 926, 1045, 948, 927, 1061, 949, 943, 1052, 973, 950,
     1053, 956, 951, 1069, 957, 975, 1076, 997, 958, 1077, 988, 959,
     1101, 989, 999, 1084, 1005, 990, 1085, 1012, 991, 1125, 1013, 1007,
     1116, 1087, 1014, 1117]
  , [     1020, 1015, 1133, 1021, 1159, 1140, 1119, 1022, 1141, 1135, 1023, 2149,
     1142, 1167, 1148, 1143, 1174, 1149, 1180, 1175, 1281, 1150, 1191, 2164,
     1151, 1182, 1284, 1204, 1183, 1285, 1205, 1199, 1296, 1229, 1206, 1292,
     1212, 1207, 1293, 1213, 1231, 1300, 1253, 1214, 1301, 1244, 1215, 1317,
     1245, 1255, 1308, 1261, 1246, 1309, 1268, 1247, 1325, 1269, 1263, 1332,
     1311, 1270, 1333, 1276]
  , [     1271, 1357, 1277, 2279, 1340, 1335, 1278, 1341, 1359, 1279, 1381, 1342,
     1411, 1372, 1343, 2294, 1373, 1383, 1414, 1389, 1374, 1415, 1396, 1375,
     1426, 1397, 1391, 1422, 2405, 1398, 1423, 1404, 1399, 1430, 1405, 1436,
     1431, 1793, 1406, 1447, 2420, 1407, 1438, 1796, 1460, 1439, 1797, 1461,
     1455, 1808, 1485, 1462, 1804, 1468, 1463, 1805, 1469, 1487, 1812, 1509,
     1470, 1813, 1500, 1471]
  , [     1829, 1501, 1511, 1820, 1517, 1502, 1821, 1524, 1503, 1837, 1525, 1519,
     1844, 1823, 1526, 1845, 1532, 1527, 1869, 1533, 2535, 1852, 1847, 1534,
     1853, 1871, 1535, 1893, 1854, 1923, 1884, 1855, 2550, 1885, 1895, 1926,
     1901, 1886, 1927, 1908, 1887, 1938, 1909, 1903, 1934, 2917, 1910, 1935,
     1916, 1911, 1942, 1917, 1948, 1943, 2925, 1918, 1959, 2932, 1919, 1950,
     2933, 1972, 1951, 3077]
  , [     1973, 1967, 2940, 1997, 1974, 2941, 1980, 1975, 3085, 1981, 1999, 3092,
     2021, 1982, 3093, 2012, 1983, 3109, 2013, 2023, 3100, 2029, 2014, 3101,
     2036, 2015, 3117, 2037, 2031, 3124, 3045, 2038, 3125, 2044, 2039, 3149,
     2045, 3047, 3132, 3053, 2046, 3133, 3060, 2047, 3173, 3061, 3055, 3164,
     3135, 3062, 3165, 3068, 3063, 3181, 3069, 3207, 3188, 3167, 3070, 3189,
     3183, 3071, 4965, 3190]
  , [     3215, 3196, 3191, 3222, 3197, 3228, 3223, 3329, 3198, 3239, 4980, 3199,
     3230, 3332, 3252, 3231, 3333, 3253, 3247, 3344, 3277, 3254, 3340, 3260,
     3255, 3341, 3261, 3279, 3348, 3301, 3262, 3349, 3292, 3263, 3365, 3293,
     3303, 3356, 3309, 3294, 3357, 3316, 3295, 3373, 3317, 3311, 3380, 3359,
     3318, 3381, 3324, 3319, 3405, 3325, 5095, 3388, 3383, 3326, 3389, 3407,
     3327, 3429, 3390, 3459]
  , [     3420, 3391, 5110, 3421, 3431, 3462, 3437, 3422, 3463, 3444, 3423, 3474,
     3445, 3439, 3470, 6245, 3446, 3471, 3452, 3447, 3478, 3453, 3484, 3479,
     3841, 3454, 3495, 6260, 3455, 3486, 3844, 3508, 3487, 3845, 3509, 3503,
     3856, 3533, 3510, 3852, 3516, 3511, 3853, 3517, 3535, 3860, 3557, 3518,
     3861, 3548, 3519, 3877, 3549, 3559, 3868, 3565, 3550, 3869, 3572, 3551,
     3885, 3573, 3567, 3892]
  , [     3871, 3574, 3893, 3580, 3575, 3917, 3581, 6375, 3900, 3895, 3582, 3901,
     3919, 3583, 3941, 3902, 3971, 3932, 3903, 6390, 3933, 3943, 3974, 3949,
     3934, 3975, 3956, 3935, 3986, 3957, 3951, 3982, 6501, 3958, 3983, 3964,
     3959, 3990, 3965, 3996, 3991, 5889, 3966, 4007, 6516, 3967, 3998, 5892,
     4020, 3999, 5893, 4021, 4015, 5904, 4045, 4022, 5900, 4028, 4023, 5901,
     4029, 4047, 5908, 4069]
  , [     4030, 5909, 4060, 4031, 5925, 4061, 4071, 5916, 4077, 4062, 5917, 4084,
     4063, 5933, 4085, 4079, 5940, 5919, 4086, 5941, 4092, 4087, 5965, 4093,
     6631, 5948, 5943, 4094, 5949, 5967, 4095, 5989, 5950, 6019, 5980, 5951,
     6646, 5981, 5991, 6022, 5997, 5982, 6023, 6004, 5983, 6034, 6005, 5999,
     6030, 7013, 6006, 6031, 6012, 6007, 6038, 6013, 6044, 6039, 7021, 6014,
     6055, 7028, 6015, 6046]
  , [     7029, 6068, 6047, 7173, 6069, 6063, 7036, 6093, 6070, 7037, 6076, 6071,
     7181, 6077, 6095, 7188, 6117, 6078, 7189, 6108, 6079, 7205, 6109, 6119,
     7196, 6125, 6110, 7197, 6132, 6111, 7213, 6133, 6127, 7220, 7141, 6134,
     7221, 6140, 6135, 7245, 6141, 7143, 7228, 7149, 6142, 7229, 7156, 6143,
     7269, 7157, 7151, 7260, 7231, 7158, 7261, 7164, 7159, 7277, 7165, 7303,
     7284, 7263, 7166, 7285]
  , [     7279, 7167]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 642,
    maskSum lsU (getMask i) = i + 225 := by decide

theorem M_ok : ∀ i ∈ Finset.range 642,
    maskSum lsU (getMask i) = i + 225 := by
  intro i hi
  have hi' : i < 642 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 225 ≤ n → n ≤ 866 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 225), ?_⟩
  have h := M_ok (n - 225) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 225 ≤ n → n + 225 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 225 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 225 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (225 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791518
