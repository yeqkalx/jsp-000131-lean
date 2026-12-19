import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 15, 16, 17, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 15, 16, 17, 25}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `496` entries for the `13` smallest labels of the row; the remaining
`35` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·239 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3715161725

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 15, 16, 17, 25}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 239

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (15, 1), (16, 1),
   (17, 1), (25, 1), (3, 3), (7, 2), (3, 4),
   (15, 2), (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (15, 1), (16, 1),
   (17, 1), (25, 1), (3, 3), (7, 2), (3, 4),
   (15, 2), (3, 5), (16, 2), (17, 2), (7, 3),
   (25, 2), (3, 6), (3, 7), (7, 4), (15, 3),
   (16, 3), (17, 3), (3, 8), (25, 3), (7, 5),
   (3, 9), (15, 4), (3, 10), (16, 4), (17, 4),
   (7, 6), (3, 11), (25, 4), (3, 12), (15, 5),
   (7, 7), (16, 5), (17, 5), (3, 13), (3, 14),
   (7, 8), (25, 5), (15, 6), (3, 15), (16, 6),
   (17, 6), (7, 9), (3, 16)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 734 + 239 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1020, 1019, 1030, 1021, 1033, 1031, 1057, 1022, 1034, 1042, 1023, 1035,
     1043, 1037, 1045, 1061, 1153, 1038, 1046, 1062, 1039, 1047, 1063, 1093,
     1050, 1066, 1052, 1051, 1067, 1053, 1069, 1077, 1159, 1054, 1070, 1078,
     1055, 1071, 1079, 1109, 1125, 1082, 1102, 1084, 1083, 1103, 1085, 1127,
     1175, 1114, 1086, 1116, 1115, 1087, 1117, 1133, 1141, 1197, 1118, 1134,
     1142, 1119, 1135, 1143]
  , [     1199, 1207, 1146, 1253, 1148, 1147, 1212, 1149, 1231, 1213, 1255, 1150,
     1242, 1214, 1151, 1243, 1215, 1245, 1261, 1269, 1334, 1246, 1262, 1270,
     1247, 1263, 1271, 1358, 1340, 1274, 1359, 1276, 1275, 1431, 1277, 1342,
     1372, 1371, 1278, 1373, 1389, 1279, 1453, 1374, 1390, 1398, 1375, 1391,
     1399, 1455, 1463, 1402, 1509, 1404, 1403, 1468, 1405, 1487, 1469, 1511,
     1406, 1498, 1470, 1407]
  , [     1499, 1471, 1501, 1517, 1525, 1627, 1502, 1518, 1526, 1503, 1519, 1527,
     1646, 1654, 1530, 1647, 1532, 1531, 1719, 1533, 1765, 1660, 1659, 1534,
     1661, 1743, 1535, 1767, 1662, 1754, 1726, 1663, 1755, 1727, 1757, 1773,
     1781, 1846, 1758, 1774, 1782, 1759, 1775, 1783, 1870, 1852, 1786, 1871,
     1788, 1787, 1943, 1789, 1854, 1884, 1883, 1790, 1885, 1901, 1791, 1965,
     1886, 1902, 1910, 1887]
  , [     1903, 1911, 1967, 1975, 1914, 2021, 1916, 1915, 1980, 1917, 1999, 1981,
     2023, 1918, 2010, 1982, 1919, 2011, 1983, 2013, 2029, 2037, 2938, 2014,
     2030, 2038, 2015, 2031, 2039, 3005, 3047, 2042, 3034, 2044, 2043, 3035,
     2045, 3037, 3053, 3061, 2046, 3038, 3054, 2047, 3039, 3055, 3063, 3075,
     5083, 3066, 5085, 3068, 3067, 3078, 3069, 3081, 3079, 3105, 3070, 3082,
     3090, 3071, 3083, 3091]
  , [     3085, 3093, 3109, 3201, 3086, 3094, 3110, 3087, 3095, 3111, 3141, 3098,
     3114, 3100, 3099, 3115, 3101, 3117, 3125, 3207, 3102, 3118, 3126, 3103,
     3119, 3127, 3157, 3173, 3130, 3150, 3132, 3131, 3151, 3133, 3175, 3223,
     3162, 3134, 3164, 3163, 3135, 3165, 3181, 3189, 3245, 3166, 3182, 3190,
     3167, 3183, 3191, 3247, 3255, 3194, 3301, 3196, 3195, 3260, 3197, 3279,
     3261, 3303, 3198, 3290]
  , [     3262, 3199, 3291, 3263, 3293, 3309, 3317, 3382, 3294, 3310, 3318, 3295,
     3311, 3319, 3406, 3388, 3322, 3407, 3324, 3323, 3479, 3325, 3390, 3420,
     3419, 3326, 3421, 3437, 3327, 3501, 3422, 3438, 3446, 3423, 3439, 3447,
     3503, 3511, 3450, 3557, 3452, 3451, 3516, 3453, 3535, 3517, 3559, 3454,
     3546, 3518, 3455, 3547, 3519, 3549, 3565, 3573, 3675, 3550, 3566, 3574,
     3551, 3567, 3575, 3694]
  , [     3702, 3578, 3695, 3580, 3579, 3767, 3581, 3813, 3708, 3707, 3582, 3709,
     3791, 3583, 3815, 3710, 3802, 3774, 3711, 3803, 3775, 3805, 3821, 3829,
     3894, 3806, 3822, 3830, 3807, 3823, 3831, 3918, 3900, 3834, 3919, 3836,
     3835, 3991, 3837, 3902, 3932, 3931, 3838, 3933, 3949, 3839, 4013, 3934,
     3950, 3958, 3935, 3951, 3959, 4015, 4023, 3962, 4069, 3964, 3963, 4028,
     3965, 4047, 4029, 4071]
  , [     3966, 4058, 4030, 3967, 4059, 4031, 4061, 4077, 4085, 6013, 4062, 4078,
     4086, 4063, 4079, 4087, 6015, 6107, 4090, 6109, 4092, 4091, 7034, 4093,
     6126, 6134, 6111, 4094, 6135, 7101, 4095, 6138, 7130, 6140, 6139, 7131,
     6141, 7133, 7149, 7157, 6142, 7134, 7150, 6143, 7135, 7151, 7159, 7171]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 496,
    maskSum lsU (getMask i) = i + 239 := by decide

theorem M_ok : ∀ i ∈ Finset.range 496,
    maskSum lsU (getMask i) = i + 239 := by
  intro i hi
  have hi' : i < 496 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 239 ≤ n → n ≤ 734 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 239), ?_⟩
  have h := M_ok (n - 239) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 239 ≤ n → n + 239 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 239 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 239 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (239 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3715161725
