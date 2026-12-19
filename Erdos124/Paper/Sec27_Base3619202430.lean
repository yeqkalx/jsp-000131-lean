import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 19, 20, 24, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 19, 20, 24, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `560` entries for the `13` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·258 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3619202430

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 19, 20, 24, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 258

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (20, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (20, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2), (20, 2), (24, 2),
   (3, 6), (30, 2), (6, 4), (3, 7), (3, 8),
   (19, 3), (6, 5), (20, 3), (24, 3), (3, 9),
   (30, 3), (6, 6), (3, 10), (19, 4), (20, 4),
   (3, 11), (6, 7), (24, 4), (3, 12), (30, 4),
   (3, 13), (6, 8), (19, 5), (20, 5), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 817 + 258 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1049, 1064, 1072, 1050, 1065, 1073, 1051, 1066, 1074, 1053, 1067, 1075,
     1054, 1069, 1077, 1055, 1070, 1078, 1123, 1071, 1079, 1080, 1103, 1111,
     1081, 1167, 1175, 1082, 1128, 1136, 1083, 1129, 1137, 1085, 1130, 1138,
     1086, 1131, 1139, 1087, 1133, 1141, 1119, 1134, 1142, 1183, 1135, 1143,
     1144, 1199, 1207, 1145, 1231, 1239, 1146, 1327, 1335, 1147, 1256, 1264,
     1149, 1257, 1265, 1150]
  , [     1258, 1266, 1151, 1259, 1267, 1215, 1261, 1269, 1247, 1262, 1270, 1343,
     1263, 1271, 1272, 1390, 1398, 1273, 1391, 1399, 1274, 1455, 1463, 1275,
     1487, 1495, 1277, 1579, 1587, 1278, 1512, 1520, 1279, 1513, 1521, 1406,
     1514, 1522, 1407, 1515, 1523, 1471, 1517, 1525, 1503, 1518, 1526, 1595,
     1519, 1527, 1528, 1642, 1650, 1529, 1643, 1651, 1530, 1645, 1653, 1531,
     1646, 1654, 1533, 1647]
  , [     1655, 1534, 1711, 1719, 1535, 1743, 1751, 1658, 1839, 1847, 1659, 1768,
     1776, 1661, 1769, 1777, 1662, 1770, 1778, 1663, 1771, 1779, 1727, 1773,
     1781, 1759, 1774, 1782, 1855, 1775, 1783, 1784, 1902, 1910, 1785, 1903,
     1911, 1786, 1967, 1975, 1787, 1999, 2007, 1789, 2794, 2802, 1790, 2024,
     2032, 1791, 2025, 2033, 1918, 2026, 2034, 1919, 2027, 2035, 1983, 2029,
     2037, 2015, 2030, 2038]
  , [     2810, 2031, 2039, 2040, 3023, 3031, 2041, 4218, 4399, 2042, 3048, 3056,
     2043, 3049, 3057, 2045, 3050, 3058, 2046, 3051, 3059, 2047, 3053, 3061,
     3039, 3054, 3062, 3079, 3055, 3063, 3064, 3081, 3089, 3065, 3082, 3090,
     3066, 3083, 3091, 3067, 3085, 3093, 3069, 3086, 3094, 3070, 3087, 3095,
     3071, 4351, 4585, 3097, 3112, 3120, 3098, 3113, 3121, 3099, 3114, 3122,
     3101, 3115, 3123, 3102]
  , [     3117, 3125, 3103, 3118, 3126, 3171, 3119, 3127, 3128, 3151, 3159, 3129,
     3215, 3223, 3130, 3176, 3184, 3131, 3177, 3185, 3133, 3178, 3186, 3134,
     3179, 3187, 3135, 3181, 3189, 3167, 3182, 3190, 3231, 3183, 3191, 3192,
     3247, 3255, 3193, 3279, 3287, 3194, 3375, 3383, 3195, 3304, 3312, 3197,
     3305, 3313, 3198, 3306, 3314, 3199, 3307, 3315, 3263, 3309, 3317, 3295,
     3310, 3318, 3391, 3311]
  , [     3319, 3320, 3438, 3446, 3321, 3439, 3447, 3322, 3503, 3511, 3323, 3535,
     3543, 3325, 3627, 3635, 3326, 3560, 3568, 3327, 3561, 3569, 3454, 3562,
     3570, 3455, 3563, 3571, 3519, 3565, 3573, 3551, 3566, 3574, 3643, 3567,
     3575, 3576, 3690, 3698, 3577, 3691, 3699, 3578, 3693, 3701, 3579, 3694,
     3702, 3581, 3695, 3703, 3582, 3759, 3767, 3583, 3791, 3799, 3706, 3887,
     3895, 3707, 3816, 3824]
  , [     3709, 3817, 3825, 3710, 3818, 3826, 3711, 3819, 3827, 3775, 3821, 3829,
     3807, 3822, 3830, 3903, 3823, 3831, 3832, 3950, 3958, 3833, 3951, 3959,
     3834, 4015, 4023, 3835, 4047, 4055, 3837, 5242, 5423, 3838, 4072, 4080,
     3839, 4073, 4081, 3966, 4074, 4082, 3967, 4075, 4083, 4031, 4077, 4085,
     4063, 4078, 4086, 5366, 4079, 4087, 4088, 5368, 5486, 4089, 5369, 5487,
     4090, 5370, 5551, 4091]
  , [     5371, 5583, 4093, 5373, 5675, 4094, 5374, 5608, 4095, 5375, 5609, 5617,
     5502, 5610, 5618, 5503, 5611, 5619, 5567, 5613, 5621, 5599, 5614, 5622,
     5691, 5615, 5623, 5624, 5738, 5746, 5625, 5739, 5747, 5626, 5741, 5749,
     5627, 5742, 5750, 5629, 5743, 5751, 5630, 5807, 5815, 5631, 5839, 5847,
     5754, 5935, 5943, 5755, 5864, 5872, 5757, 5865, 5873, 5758, 5866, 5874,
     5759, 5867, 5875, 5823]
  , [     5869, 5877, 5855, 5870, 5878, 5951, 5871, 5879, 5880, 5998, 6006, 5881,
     5999, 6007, 5882, 6063, 6071, 5883, 6095, 6103, 5885, 6890, 6898, 5886,
     6120, 6128, 5887, 6121, 6129, 6014, 6122, 6130, 6015, 6123, 6131, 6079,
     6125, 6133, 6111, 6126, 6134, 6906, 6127, 6135, 6136, 7119, 7127, 6137]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 560,
    maskSum lsU (getMask i) = i + 258 := by decide

theorem M_ok : ∀ i ∈ Finset.range 560,
    maskSum lsU (getMask i) = i + 258 := by
  intro i hi
  have hi' : i < 560 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 258 ≤ n → n ≤ 817 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 258), ?_⟩
  have h := M_ok (n - 258) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 258 ≤ n → n + 258 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 258 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 258 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (258 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3619202430
