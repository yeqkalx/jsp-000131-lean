import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 20, 22, 24, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 20, 22, 24, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `598` entries for the `13` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·260 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3620222430

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 20, 22, 24, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 260

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (20, 1), (22, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (20, 1), (22, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (20, 2), (22, 2), (24, 2),
   (3, 6), (30, 2), (6, 4), (3, 7), (3, 8),
   (6, 5), (20, 3), (22, 3), (24, 3), (3, 9),
   (30, 3), (6, 6), (3, 10), (20, 4), (3, 11),
   (22, 4), (6, 7), (24, 4), (3, 12), (30, 4),
   (3, 13), (6, 8), (20, 5), (3, 14), (22, 5),
   (24, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 857 + 260 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1064, 1049, 1072, 1065, 1050, 1073, 1066, 1051, 1074, 1067, 1053, 1075,
     1069, 1054, 1077, 1070, 1055, 1078, 1071, 1125, 1079, 1103, 1080, 1111,
     1167, 1081, 1175, 1128, 1082, 1136, 1129, 1083, 1137, 1130, 1085, 1138,
     1131, 1086, 1139, 1133, 1087, 1141, 1134, 1119, 1142, 1135, 1183, 1143,
     1199, 1144, 1207, 1231, 1145, 1239, 1327, 1146, 1335, 1256, 1147, 1264,
     1257, 1149, 1265, 1258]
  , [     1150, 1266, 1259, 1151, 1267, 1261, 1215, 1269, 1262, 1247, 1270, 1263,
     1343, 1271, 1390, 1272, 1398, 1391, 1273, 1399, 1455, 1274, 1463, 1487,
     1275, 1495, 1579, 1277, 1587, 1512, 1278, 1520, 1513, 1279, 1521, 1514,
     1406, 1522, 1515, 1407, 1523, 1517, 1471, 1525, 1518, 1503, 1526, 1519,
     1595, 1527, 1642, 1528, 1650, 1643, 1529, 1651, 1645, 1530, 1653, 1646,
     1531, 1654, 1647, 1533]
  , [     1655, 1711, 1534, 1719, 1743, 1535, 1751, 1839, 1658, 1847, 1768, 1659,
     1776, 1769, 1661, 1777, 1770, 1662, 1778, 1771, 1663, 1779, 1773, 1727,
     1781, 1774, 1759, 1782, 1775, 1855, 1783, 1902, 1784, 1910, 1903, 1785,
     1911, 1967, 1786, 1975, 1999, 1787, 2007, 2794, 1789, 2802, 2024, 1790,
     2032, 2025, 1791, 2033, 2026, 1918, 2034, 2027, 1919, 2035, 2029, 1983,
     2037, 2030, 2015, 2038]
  , [     2031, 2810, 2039, 3023, 2040, 3031, 4149, 2041, 4127, 3048, 2042, 3056,
     3049, 2043, 3057, 3050, 2045, 3058, 3051, 2046, 3059, 3053, 2047, 3061,
     3054, 3039, 3062, 3055, 4203, 3063, 3081, 3064, 3089, 3082, 3065, 3090,
     3083, 3066, 3091, 3085, 3067, 3093, 3086, 3069, 3094, 3087, 3070, 3095,
     4407, 3071, 4219, 3112, 3097, 3120, 3113, 3098, 3121, 3114, 3099, 3122,
     3115, 3101, 3123, 3117]
  , [     3102, 3125, 3118, 3103, 3126, 3119, 3173, 3127, 3151, 3128, 3159, 3215,
     3129, 3223, 3176, 3130, 3184, 3177, 3131, 3185, 3178, 3133, 3186, 3179,
     3134, 3187, 3181, 3135, 3189, 3182, 3167, 3190, 3183, 3231, 3191, 3247,
     3192, 3255, 3279, 3193, 3287, 3375, 3194, 3383, 3304, 3195, 3312, 3305,
     3197, 3313, 3306, 3198, 3314, 3307, 3199, 3315, 3309, 3263, 3317, 3310,
     3295, 3318, 3311, 3391]
  , [     3319, 3438, 3320, 3446, 3439, 3321, 3447, 3503, 3322, 3511, 3535, 3323,
     3543, 3627, 3325, 3635, 3560, 3326, 3568, 3561, 3327, 3569, 3562, 3454,
     3570, 3563, 3455, 3571, 3565, 3519, 3573, 3566, 3551, 3574, 3567, 3643,
     3575, 3690, 3576, 3698, 3691, 3577, 3699, 3693, 3578, 3701, 3694, 3579,
     3702, 3695, 3581, 3703, 3759, 3582, 3767, 3791, 3583, 3799, 3887, 3706,
     3895, 3816, 3707, 3824]
  , [     3817, 3709, 3825, 3818, 3710, 3826, 3819, 3711, 3827, 3821, 3775, 3829,
     3822, 3807, 3830, 3823, 3903, 3831, 3950, 3832, 3958, 3951, 3833, 3959,
     4015, 3834, 4023, 4047, 3835, 4055, 5173, 3837, 5151, 4072, 3838, 4080,
     4073, 3839, 4081, 4074, 3966, 4082, 4075, 3967, 4083, 4077, 4031, 4085,
     4078, 4063, 4086, 4079, 5227, 4087, 5235, 4088, 5183, 5237, 4089, 5215,
     5238, 4090, 5279, 5239]
  , [     4091, 5240, 5303, 4093, 5241, 5335, 4094, 5242, 5431, 4095, 5243, 5360,
     5353, 5245, 5361, 5354, 5246, 5362, 5355, 5247, 5363, 5357, 5311, 5365,
     5358, 5343, 5366, 5359, 5439, 5367, 5486, 5368, 5494, 5487, 5369, 5495,
     5551, 5370, 5559, 5583, 5371, 5591, 5675, 5373, 5683, 5608, 5374, 5616,
     5609, 5375, 5617, 5610, 5502, 5618, 5611, 5503, 5619, 5613, 5567, 5621,
     5614, 5599, 5622, 5615]
  , [     5691, 5623, 5738, 5624, 5746, 5739, 5625, 5747, 5741, 5626, 5749, 5742,
     5627, 5750, 5743, 5629, 5751, 5807, 5630, 5815, 5839, 5631, 5847, 5935,
     5754, 5943, 5864, 5755, 5872, 5865, 5757, 5873, 5866, 5758, 5874, 5867,
     5759, 5875, 5869, 5823, 5877, 5870, 5855, 5878, 5871, 5951, 5879, 5998,
     5880, 6006, 5999, 5881, 6007, 6063, 5882, 6071, 6095, 5883, 6103, 6890,
     5885, 6898, 6120, 5886]
  , [     6128, 6121, 5887, 6129, 6122, 6014, 6130, 6123, 6015, 6131, 6125, 6079,
     6133, 6126, 6111, 6134, 6127, 6906, 6135, 7119, 6136, 7127]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 598,
    maskSum lsU (getMask i) = i + 260 := by decide

theorem M_ok : ∀ i ∈ Finset.range 598,
    maskSum lsU (getMask i) = i + 260 := by
  intro i hi
  have hi' : i < 598 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 260 ≤ n → n ≤ 857 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3620222430
