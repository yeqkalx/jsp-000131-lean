import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 19, 22, 27, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 19, 22, 27, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `517` entries for the `13` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·282 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3619222730

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 19, 22, 27, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 282

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (22, 1),
   (3, 3), (27, 1), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (22, 1),
   (3, 3), (27, 1), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2), (22, 2), (3, 6),
   (27, 2), (30, 2), (6, 4), (3, 7), (3, 8),
   (19, 3), (6, 5), (22, 3), (3, 9), (27, 3),
   (30, 3), (6, 6), (3, 10), (19, 4), (3, 11),
   (22, 4), (6, 7), (3, 12), (27, 4), (30, 4),
   (3, 13), (6, 8), (19, 5), (3, 14), (22, 5),
   (6, 9), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 798 + 282 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1125, 1079, 1080, 1126, 1175, 1081, 1127, 1128, 1082, 1191, 1129, 1083,
     1318, 1130, 1085, 1319, 1131, 1086, 1248, 1133, 1087, 1249, 1134, 1183,
     1250, 1135, 1310, 1251, 1143, 1144, 1253, 1207, 1145, 1254, 1327, 1146,
     1255, 1256, 1147, 1382, 1257, 1149, 1383, 1258, 1150, 1447, 1259, 1151,
     1570, 1261, 1215, 1571, 1262, 1342, 1504, 1263, 1343, 1505, 1271, 1272,
     1506, 1391, 1273, 1507]
  , [     1399, 1274, 1509, 1463, 1275, 1510, 1579, 1277, 1511, 1512, 1278, 1634,
     1513, 1279, 1635, 1514, 1406, 1637, 1515, 1407, 1638, 1517, 1471, 1639,
     1518, 1594, 1703, 1519, 1595, 1830, 1527, 1528, 1831, 1643, 1529, 1760,
     1645, 1530, 1761, 1646, 1531, 1762, 1647, 1533, 1763, 1655, 1534, 1765,
     1719, 1535, 1766, 1839, 1658, 1767, 1768, 1659, 1894, 1769, 1661, 1895,
     1770, 1662, 1959, 1771]
  , [     1663, 2785, 1773, 1727, 2786, 1774, 1854, 2016, 1775, 1855, 2017, 1783,
     1784, 2018, 1903, 1785, 2019, 1911, 1786, 2021, 1975, 1787, 2022, 2794,
     1789, 2023, 2024, 1790, 4155, 2025, 1791, 4157, 2026, 1918, 3040, 2027,
     1919, 3041, 2029, 1983, 3042, 2030, 2809, 3043, 2031, 2810, 3045, 2039,
     2040, 3046, 4326, 2041, 3047, 3048, 2042, 3074, 3049, 2043, 3075, 3050,
     2045, 3077, 3051, 2046]
  , [     3078, 3053, 2047, 3079, 3054, 4334, 4414, 3055, 4335, 4415, 3063, 3064,
     3104, 3083, 3065, 3105, 3085, 3066, 3106, 3086, 3067, 3107, 3087, 3069,
     3109, 3095, 3070, 3110, 4706, 3071, 3111, 3112, 3098, 3207, 3113, 3099,
     3334, 3114, 3101, 3168, 3115, 3102, 3169, 3117, 3103, 3170, 3118, 4599,
     3171, 3119, 4715, 3173, 3127, 3128, 3174, 3223, 3129, 3175, 3176, 3130,
     3239, 3177, 3131, 3366]
  , [     3178, 3133, 3367, 3179, 3134, 3296, 3181, 3135, 3297, 3182, 3231, 3298,
     3183, 3358, 3299, 3191, 3192, 3301, 3255, 3193, 3302, 3375, 3194, 3303,
     3304, 3195, 3430, 3305, 3197, 3431, 3306, 3198, 3495, 3307, 3199, 3618,
     3309, 3263, 3619, 3310, 3390, 3552, 3311, 3391, 3553, 3319, 3320, 3554,
     3439, 3321, 3555, 3447, 3322, 3557, 3511, 3323, 3558, 3627, 3325, 3559,
     3560, 3326, 3682, 3561]
  , [     3327, 3683, 3562, 3454, 3685, 3563, 3455, 3686, 3565, 3519, 3687, 3566,
     3642, 3751, 3567, 3643, 3878, 3575, 3576, 3879, 3691, 3577, 3808, 3693,
     3578, 3809, 3694, 3579, 3810, 3695, 3581, 3811, 3703, 3582, 3813, 3767,
     3583, 3814, 3887, 3706, 3815, 3816, 3707, 3942, 3817, 3709, 3943, 3818,
     3710, 4007, 3819, 3711, 5179, 3821, 3775, 5181, 3822, 3902, 4064, 3823,
     3903, 4065, 3831, 3832]
  , [     4066, 3951, 3833, 4067, 3959, 3834, 4069, 4023, 3835, 4070, 5350, 3837,
     4071, 4072, 3838, 5243, 4073, 3839, 5245, 4074, 3966, 5246, 4075, 3967,
     5247, 4077, 4031, 5311, 4078, 5358, 5438, 4079, 5359, 5439, 4087, 4088,
     5368, 5602, 4089, 5369, 5603, 4090, 5370, 5605, 4091, 5371, 5606, 4093,
     5373, 5607, 4094, 5374, 5730, 4095, 5375, 5731, 5610, 5502, 5733, 5611,
     5503, 5734, 5613, 5567]
  , [     5735, 5614, 5690, 5799, 5615, 5691, 5926, 5623, 5624, 5927, 5739, 5625,
     5856, 5741, 5626, 5857, 5742, 5627, 5858, 5743, 5629, 5859, 5751, 5630,
     5861, 5815, 5631, 5862, 5935, 5754, 5863, 5864, 5755, 5990, 5865, 5757,
     5991, 5866, 5758, 6055, 5867, 5759, 6881, 5869, 5823, 6882, 5870, 5950,
     6112, 5871, 5951, 6113, 5879, 5880, 6114, 5999, 5881, 6115, 6007, 5882,
     6117, 6071, 5883, 6118]
  , [     6890, 5885, 6119, 6120, 5886]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 517,
    maskSum lsU (getMask i) = i + 282 := by decide

theorem M_ok : ∀ i ∈ Finset.range 517,
    maskSum lsU (getMask i) = i + 282 := by
  intro i hi
  have hi' : i < 517 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 282 ≤ n → n ≤ 798 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 282), ?_⟩
  have h := M_ok (n - 282) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 282 ≤ n → n + 282 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 282 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 282 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (282 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3619222730
