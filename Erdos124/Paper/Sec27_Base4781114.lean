import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `522` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·316 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 316

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (14, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (14, 2), (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (14, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (14, 2), (4, 4), (7, 3), (8, 3), (4, 5),
   (11, 3), (7, 4), (14, 3), (4, 6), (8, 4),
   (11, 4), (4, 7), (7, 5), (8, 5), (14, 4),
   (4, 8), (7, 6), (11, 5), (4, 9), (8, 6),
   (14, 5), (7, 7), (4, 10), (11, 6), (8, 7),
   (4, 11), (7, 8), (14, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 837 + 316 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     970, 967, 993, 978, 971, 973, 996, 979, 974, 995, 997, 982,
     975, 998, 986, 983, 1002, 999, 987, 989, 1003, 1005, 990, 1011,
     1006, 1242, 991, 1014, 1007, 1243, 1018, 1015, 1261, 1246, 1019, 1021,
     1445, 1247, 1022, 1263, 1434, 1274, 1023, 1447, 1435, 1275, 1277, 1453,
     1438, 1278, 1454, 4132, 1439, 1279, 1455, 4133, 1466, 1463, 1604, 4122,
     1467, 1469, 1605, 4123]
  , [     1470, 1476, 1632, 2256, 1471, 1477, 1633, 1488, 1478, 1504, 1636, 1482,
     1479, 1505, 1490, 1483, 1485, 1508, 1491, 1486, 1507, 1509, 1494, 1487,
     1510, 1498, 1495, 1514, 1511, 1499, 1501, 1515, 1517, 1502, 1523, 1518,
     1703, 1503, 1526, 1519, 1709, 1530, 1527, 1710, 2462, 1531, 1533, 1711,
     2463, 1534, 1719, 4205, 2490, 1535, 1725, 4261, 2491, 1726, 1732, 4250,
     2494, 1727, 1733, 4251]
  , [     1744, 1734, 1760, 2512, 1738, 1735, 1761, 1746, 1739, 1741, 1764, 1747,
     1742, 1763, 1765, 1750, 1743, 1766, 1754, 1751, 1770, 1767, 1755, 1757,
     1771, 1773, 1758, 1779, 1774, 1957, 1759, 1782, 1775, 1946, 1786, 1783,
     1959, 1947, 1787, 1789, 1965, 1950, 1790, 1966, 3099, 1951, 1791, 1967,
     3102, 1978, 1975, 4333, 3103, 1979, 1981, 4517, 3130, 1982, 1988, 4506,
     2768, 1983, 1989, 4507]
  , [     2000, 1990, 2016, 2770, 1994, 1991, 2017, 2002, 1995, 1997, 2020, 2003,
     1998, 2019, 2021, 2006, 1999, 2022, 2010, 2007, 2026, 2023, 2011, 2013,
     2027, 2029, 2014, 2035, 2030, 2970, 2015, 2038, 2031, 2971, 2042, 2039,
     2989, 2974, 2043, 2045, 3226, 2975, 2046, 2991, 3227, 3002, 2047, 3245,
     3230, 3003, 3005, 4589, 3231, 3006, 3012, 4775, 3258, 3007, 3013, 4781,
     3024, 3014, 3040, 5146]
  , [     3018, 3015, 3041, 3026, 3019, 3021, 3044, 3027, 3022, 3043, 3045, 3030,
     3023, 3046, 3034, 3031, 3050, 3047, 3035, 3037, 3051, 3053, 3038, 3059,
     3054, 3290, 3039, 3062, 3055, 3291, 3066, 3063, 3309, 3294, 3067, 3069,
     3493, 3295, 3070, 3311, 3482, 3322, 3071, 3495, 3483, 3323, 3325, 3501,
     3486, 3326, 3502, 4847, 3487, 3327, 3503, 5031, 3514, 3511, 3652, 5037,
     3515, 3517, 3653, 5274]
  , [     3518, 3524, 3680, 5275, 3519, 3525, 3681, 3536, 3526, 3552, 3684, 3530,
     3527, 3553, 3538, 3531, 3533, 3556, 3539, 3534, 3555, 3557, 3542, 3535,
     3558, 3546, 3543, 3562, 3559, 3547, 3549, 3563, 3565, 3550, 3571, 3566,
     3751, 3551, 3574, 3567, 3757, 3578, 3575, 3758, 5101, 3579, 3581, 3759,
     5338, 3582, 3767, 5103, 5339, 3583, 3773, 5357, 5342, 3774, 3780, 5541,
     5343, 3775, 3781, 5530]
  , [     3792, 3782, 3808, 5531, 3786, 3783, 3809, 3794, 3787, 3789, 3812, 3795,
     3790, 3811, 3813, 3798, 3791, 3814, 3802, 3799, 3818, 3815, 3803, 3805,
     3819, 3821, 3806, 3827, 3822, 4005, 3807, 3830, 3823, 3994, 3834, 3831,
     4007, 3995, 3835, 3837, 4013, 3998, 3838, 4014, 5605, 3999, 3839, 4015,
     5594, 4026, 4023, 5607, 5595, 4027, 4029, 5613, 5598, 4030, 4036, 5799,
     5599, 4031, 4037, 5805]
  , [     4048, 4038, 4064, 6558, 4042, 4039, 4065, 4050, 4043, 4045, 4068, 4051,
     4046, 4067, 4069, 4054, 4047, 4070, 4058, 4055, 4074, 4071, 4059, 4061,
     4075, 4077, 4062, 4083, 4078, 5857, 4063, 4086, 4079, 5860, 4090, 4087,
     5859, 5861, 4091, 4093, 5862, 5850, 4094, 5866, 5863, 5851, 4095, 5867,
     5869, 5854, 5875, 5870, 6053, 5855, 5878, 5871, 6042, 5882, 5879, 6055,
     6043, 5883, 5885, 6061]
  , [     6046, 5886, 6062, 7195, 6047, 5887, 6063, 7198, 6074, 6071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 522,
    maskSum lsU (getMask i) = i + 316 := by decide

theorem M_ok : ∀ i ∈ Finset.range 522,
    maskSum lsU (getMask i) = i + 316 := by
  intro i hi
  have hi' : i < 522 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 316 ≤ n → n ≤ 837 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 316), ?_⟩
  have h := M_ok (n - 316) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 316 ≤ n → n + 316 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 316 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 316 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (316 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781114
