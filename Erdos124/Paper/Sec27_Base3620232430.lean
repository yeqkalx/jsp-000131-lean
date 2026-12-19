import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 20, 23, 24, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 20, 23, 24, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `557` entries for the `13` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·281 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3620232430

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 20, 23, 24, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 281

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (20, 1), (23, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (20, 1), (23, 1),
   (24, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (20, 2), (23, 2), (24, 2),
   (3, 6), (30, 2), (6, 4), (3, 7), (3, 8),
   (6, 5), (20, 3), (23, 3), (24, 3), (3, 9),
   (30, 3), (6, 6), (3, 10), (20, 4), (3, 11),
   (23, 4), (6, 7), (24, 4), (3, 12), (30, 4),
   (3, 13), (6, 8), (20, 5), (3, 14), (23, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 837 + 281 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1079, 1126, 1080, 1111, 1127, 1081, 1128, 1191, 1082, 1129, 1223, 1083,
     1130, 1319, 1085, 1131, 1248, 1086, 1133, 1249, 1087, 1134, 1250, 1119,
     1135, 1251, 1183, 1143, 1253, 1144, 1207, 1254, 1145, 1239, 1255, 1146,
     1256, 1382, 1147, 1257, 1383, 1149, 1258, 1447, 1150, 1259, 1479, 1151,
     1261, 1571, 1215, 1262, 1504, 1247, 1263, 1505, 1343, 1271, 1506, 1272,
     1391, 1507, 1273, 1399]
  , [     1509, 1274, 1463, 1510, 1275, 1495, 1511, 1277, 1512, 1634, 1278, 1513,
     1635, 1279, 1514, 1637, 1406, 1515, 1638, 1407, 1517, 1639, 1471, 1518,
     1703, 1503, 1519, 1735, 1595, 1527, 1831, 1528, 1643, 1760, 1529, 1645,
     1761, 1530, 1646, 1762, 1531, 1647, 1763, 1533, 1655, 1765, 1534, 1719,
     1766, 1535, 1751, 1767, 1658, 1768, 1894, 1659, 1769, 1895, 1661, 1770,
     1959, 1662, 1771, 1991]
  , [     1663, 1773, 2786, 1727, 1774, 2016, 1759, 1775, 2017, 1855, 1783, 2018,
     1784, 1903, 2019, 1785, 1911, 2021, 1786, 1975, 2022, 1787, 2007, 2023,
     1789, 2024, 3015, 1790, 2025, 4111, 1791, 2026, 3040, 1918, 2027, 3041,
     1919, 2029, 3042, 1983, 2030, 3043, 2015, 2031, 3045, 2810, 2039, 3046,
     2040, 3031, 3047, 2041, 3048, 3073, 2042, 3049, 3074, 2043, 3050, 3075,
     2045, 3051, 3077, 2046]
  , [     3053, 3078, 2047, 3054, 3079, 3039, 3055, 4203, 4320, 3063, 3104, 3064,
     3082, 3105, 3065, 3083, 3106, 3066, 3085, 3107, 3067, 3086, 3109, 3069,
     3087, 3110, 3070, 3095, 3111, 3071, 3112, 3143, 3097, 3113, 3207, 3098,
     3114, 3168, 3099, 3115, 3169, 3101, 3117, 3170, 3102, 3118, 3171, 3103,
     3119, 3173, 4578, 3127, 3174, 3128, 3159, 3175, 3129, 3176, 3239, 3130,
     3177, 3271, 3131, 3178]
  , [     3367, 3133, 3179, 3296, 3134, 3181, 3297, 3135, 3182, 3298, 3167, 3183,
     3299, 3231, 3191, 3301, 3192, 3255, 3302, 3193, 3287, 3303, 3194, 3304,
     3430, 3195, 3305, 3431, 3197, 3306, 3495, 3198, 3307, 3527, 3199, 3309,
     3619, 3263, 3310, 3552, 3295, 3311, 3553, 3391, 3319, 3554, 3320, 3439,
     3555, 3321, 3447, 3557, 3322, 3511, 3558, 3323, 3543, 3559, 3325, 3560,
     3682, 3326, 3561, 3683]
  , [     3327, 3562, 3685, 3454, 3563, 3686, 3455, 3565, 3687, 3519, 3566, 3751,
     3551, 3567, 3783, 3643, 3575, 3879, 3576, 3691, 3808, 3577, 3693, 3809,
     3578, 3694, 3810, 3579, 3695, 3811, 3581, 3703, 3813, 3582, 3767, 3814,
     3583, 3799, 3815, 3706, 3816, 3942, 3707, 3817, 3943, 3709, 3818, 4007,
     3710, 3819, 4039, 3711, 3821, 5135, 3775, 3822, 4064, 3807, 3823, 4065,
     3903, 3831, 4066, 3832]
  , [     3951, 4067, 3833, 3959, 4069, 3834, 4023, 4070, 3835, 4055, 4071, 3837,
     4072, 5167, 3838, 4073, 5175, 3839, 4074, 5207, 3966, 4075, 5224, 3967,
     4077, 5225, 4031, 4078, 5226, 4063, 4079, 5227, 5344, 4087, 5229, 4088,
     5183, 5230, 4089, 5215, 5231, 4090, 5279, 5239, 4091, 5240, 5303, 4093,
     5241, 5335, 4094, 5242, 5352, 4095, 5243, 5353, 5479, 5245, 5354, 5543,
     5246, 5355, 5575, 5247]
  , [     5357, 5667, 5311, 5358, 5600, 5343, 5359, 5601, 5439, 5367, 5602, 5368,
     5487, 5603, 5369, 5495, 5605, 5370, 5559, 5606, 5371, 5591, 5607, 5373,
     5608, 5730, 5374, 5609, 5731, 5375, 5610, 5733, 5502, 5611, 5734, 5503,
     5613, 5735, 5567, 5614, 5799, 5599, 5615, 5831, 5691, 5623, 5927, 5624,
     5739, 5856, 5625, 5741, 5857, 5626, 5742, 5858, 5627, 5743, 5859, 5629,
     5751, 5861, 5630, 5815]
  , [     5862, 5631, 5847, 5863, 5754, 5864, 5990, 5755, 5865, 5991, 5757, 5866,
     6055, 5758, 5867, 6087, 5759, 5869, 6882, 5823, 5870, 6112, 5855, 5871,
     6113, 5951, 5879, 6114, 5880, 5999, 6115, 5881, 6007, 6117, 5882, 6071,
     6118, 5883, 6103, 6119, 5885, 6120, 7111, 5886, 6121]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 557,
    maskSum lsU (getMask i) = i + 281 := by decide

theorem M_ok : ∀ i ∈ Finset.range 557,
    maskSum lsU (getMask i) = i + 281 := by
  intro i hi
  have hi' : i < 557 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 281 ≤ n → n ≤ 837 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 281), ?_⟩
  have h := M_ok (n - 281) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 281 ≤ n → n + 281 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 281 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 281 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (281 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3620232430
