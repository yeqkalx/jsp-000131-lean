import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 19, 23, 24, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 19, 23, 24, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `557` entries for the `13` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·261 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3619232430

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 19, 23, 24, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 261

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (23, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (23, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2), (23, 2), (24, 2),
   (3, 6), (30, 2), (6, 4), (3, 7), (3, 8),
   (19, 3), (6, 5), (23, 3), (24, 3), (3, 9),
   (30, 3), (6, 6), (3, 10), (19, 4), (3, 11),
   (23, 4), (6, 7), (24, 4), (3, 12), (30, 4),
   (3, 13), (6, 8), (19, 5), (3, 14), (23, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 817 + 261 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1049, 1065, 1072, 1050, 1066, 1073, 1051, 1067, 1074, 1053, 1069, 1075,
     1054, 1070, 1077, 1055, 1071, 1078, 1125, 1103, 1079, 1080, 1167, 1111,
     1081, 1128, 1175, 1082, 1129, 1136, 1083, 1130, 1137, 1085, 1131, 1138,
     1086, 1133, 1139, 1087, 1134, 1141, 1119, 1135, 1142, 1183, 1199, 1143,
     1144, 1231, 1207, 1145, 1327, 1239, 1146, 1256, 1335, 1147, 1257, 1264,
     1149, 1258, 1265, 1150]
  , [     1259, 1266, 1151, 1261, 1267, 1215, 1262, 1269, 1247, 1263, 1270, 1343,
     1390, 1271, 1272, 1391, 1398, 1273, 1455, 1399, 1274, 1487, 1463, 1275,
     1579, 1495, 1277, 1512, 1587, 1278, 1513, 1520, 1279, 1514, 1521, 1406,
     1515, 1522, 1407, 1517, 1523, 1471, 1518, 1525, 1503, 1519, 1526, 1595,
     1642, 1527, 1528, 1643, 1650, 1529, 1645, 1651, 1530, 1646, 1653, 1531,
     1647, 1654, 1533, 1711]
  , [     1655, 1534, 1743, 1719, 1535, 1839, 1751, 1658, 1768, 1847, 1659, 1769,
     1776, 1661, 1770, 1777, 1662, 1771, 1778, 1663, 1773, 1779, 1727, 1774,
     1781, 1759, 1775, 1782, 1855, 1902, 1783, 1784, 1903, 1910, 1785, 1967,
     1911, 1786, 1999, 1975, 1787, 2794, 2007, 1789, 2024, 2802, 1790, 2025,
     2032, 1791, 2026, 2033, 1918, 2027, 2034, 1919, 2029, 2035, 1983, 2030,
     2037, 2015, 2031, 2038]
  , [     2810, 3023, 2039, 2040, 4217, 3031, 2041, 3048, 4328, 2042, 3049, 3056,
     2043, 3050, 3057, 2045, 3051, 3058, 2046, 3053, 3059, 2047, 3054, 3061,
     3039, 3055, 3062, 4342, 3081, 3063, 3064, 3082, 3089, 3065, 3083, 3090,
     3066, 3085, 3091, 3067, 3086, 3093, 3069, 3087, 3094, 3070, 4350, 3095,
     3071, 3112, 4586, 3097, 3113, 3120, 3098, 3114, 3121, 3099, 3115, 3122,
     3101, 3117, 3123, 3102]
  , [     3118, 3125, 3103, 3119, 3126, 3173, 3151, 3127, 3128, 3215, 3159, 3129,
     3176, 3223, 3130, 3177, 3184, 3131, 3178, 3185, 3133, 3179, 3186, 3134,
     3181, 3187, 3135, 3182, 3189, 3167, 3183, 3190, 3231, 3247, 3191, 3192,
     3279, 3255, 3193, 3375, 3287, 3194, 3304, 3383, 3195, 3305, 3312, 3197,
     3306, 3313, 3198, 3307, 3314, 3199, 3309, 3315, 3263, 3310, 3317, 3295,
     3311, 3318, 3391, 3438]
  , [     3319, 3320, 3439, 3446, 3321, 3503, 3447, 3322, 3535, 3511, 3323, 3627,
     3543, 3325, 3560, 3635, 3326, 3561, 3568, 3327, 3562, 3569, 3454, 3563,
     3570, 3455, 3565, 3571, 3519, 3566, 3573, 3551, 3567, 3574, 3643, 3690,
     3575, 3576, 3691, 3698, 3577, 3693, 3699, 3578, 3694, 3701, 3579, 3695,
     3702, 3581, 3759, 3703, 3582, 3791, 3767, 3583, 3887, 3799, 3706, 3816,
     3895, 3707, 3817, 3824]
  , [     3709, 3818, 3825, 3710, 3819, 3826, 3711, 3821, 3827, 3775, 3822, 3829,
     3807, 3823, 3830, 3903, 3950, 3831, 3832, 3951, 3958, 3833, 4015, 3959,
     3834, 4047, 4023, 3835, 5241, 4055, 3837, 4072, 5352, 3838, 4073, 4080,
     3839, 4074, 4081, 3966, 4075, 4082, 3967, 4077, 4083, 4031, 4078, 4085,
     4063, 4079, 4086, 5366, 5439, 4087, 4088, 5368, 5487, 4089, 5369, 5551,
     4090, 5370, 5583, 4091]
  , [     5371, 5675, 4093, 5373, 5608, 4094, 5374, 5609, 4095, 5375, 5610, 5617,
     5502, 5611, 5618, 5503, 5613, 5619, 5567, 5614, 5621, 5599, 5615, 5622,
     5691, 5738, 5623, 5624, 5739, 5746, 5625, 5741, 5747, 5626, 5742, 5749,
     5627, 5743, 5750, 5629, 5807, 5751, 5630, 5839, 5815, 5631, 5935, 5847,
     5754, 5864, 5943, 5755, 5865, 5872, 5757, 5866, 5873, 5758, 5867, 5874,
     5759, 5869, 5875, 5823]
  , [     5870, 5877, 5855, 5871, 5878, 5951, 5998, 5879, 5880, 5999, 6006, 5881,
     6063, 6007, 5882, 6095, 6071, 5883, 6890, 6103, 5885, 6120, 6898, 5886,
     6121, 6128, 5887, 6122, 6129, 6014, 6123, 6130, 6015, 6125, 6131, 6079,
     6126, 6133, 6111, 6127, 6134, 6906, 7119, 6135, 6136]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 557,
    maskSum lsU (getMask i) = i + 261 := by decide

theorem M_ok : ∀ i ∈ Finset.range 557,
    maskSum lsU (getMask i) = i + 261 := by
  intro i hi
  have hi' : i < 557 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 261 ≤ n → n ≤ 817 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 261), ?_⟩
  have h := M_ok (n - 261) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 261 ≤ n → n + 261 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 261 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 261 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (261 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3619232430
