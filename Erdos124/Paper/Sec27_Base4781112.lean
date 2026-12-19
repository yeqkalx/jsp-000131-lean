import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 11, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 11, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `624` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·238 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781112

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 11, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 238

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (12, 2), (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (12, 2), (4, 4), (7, 3), (8, 3), (4, 5),
   (11, 3), (12, 3), (7, 4), (4, 6), (8, 4),
   (11, 4), (4, 7), (7, 5), (12, 4), (8, 5),
   (4, 8), (7, 6), (11, 5), (12, 5), (4, 9),
   (8, 6), (7, 7), (4, 10), (11, 6), (8, 7),
   (12, 6), (4, 11), (7, 8)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 861 + 238 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     705, 702, 1143, 706, 708, 703, 1149, 707, 709, 1150, 1205, 710,
     721, 1151, 714, 711, 724, 1207, 715, 717, 725, 1213, 718, 726,
     741, 2050, 719, 727, 753, 906, 731, 733, 756, 907, 734, 749,
     757, 910, 735, 758, 2059, 911, 751, 759, 2062, 923, 763, 765,
     2063, 926, 766, 949, 1418, 927, 767, 1268, 1419, 943, 951, 1269,
     960, 955, 957, 1588]
  , [     961, 958, 1271, 962, 964, 959, 1277, 963, 965, 1278, 1461, 966,
     977, 1279, 970, 967, 980, 1463, 971, 973, 981, 1469, 974, 982,
     997, 2123, 975, 983, 1009, 2126, 987, 989, 1012, 2127, 990, 1005,
     1013, 1482, 991, 1014, 1637, 1483, 1007, 1015, 1649, 1486, 1019, 1021,
     1652, 1487, 1022, 1521, 1653, 1499, 1023, 1524, 2206, 1502, 1517, 1525,
     2207, 1503, 1526, 1661]
  , [     2223, 1519, 1527, 1717, 2235, 1531, 1533, 2241, 2238, 1534, 1719, 2244,
     1728, 1535, 1725, 2245, 1729, 1726, 2246, 1730, 1732, 1727, 2247, 1731,
     1733, 2251, 2253, 1734, 1745, 2254, 1738, 1735, 1748, 2255, 1739, 1741,
     1749, 2267, 1742, 1750, 1765, 2270, 1743, 1751, 1777, 1930, 1755, 1757,
     1780, 1931, 1758, 1773, 1781, 1934, 1759, 1782, 2462, 1935, 1775, 1783,
     2463, 1947, 1787, 1789]
  , [     2479, 1950, 1790, 1973, 2491, 1951, 1791, 2497, 2494, 1967, 1975, 2500,
     1984, 1979, 1981, 2501, 1985, 1982, 2502, 1986, 1988, 1983, 2503, 1987,
     1989, 2507, 2509, 1990, 2001, 2510, 1994, 1991, 2004, 2511, 1995, 1997,
     2005, 2523, 1998, 2006, 2021, 2526, 1999, 2007, 2033, 2527, 2011, 2013,
     2036, 2543, 2014, 2029, 2037, 2555, 2015, 2038, 3211, 2558, 2031, 2039,
     2752, 2559, 2043, 2045]
  , [     2753, 2750, 2046, 2754, 2756, 2751, 2047, 2755, 2757, 3198, 3253, 2758,
     2769, 3199, 2762, 2759, 2772, 3255, 2763, 2765, 2773, 3261, 2766, 2774,
     2789, 5169, 2767, 2775, 2801, 2954, 2779, 2781, 2804, 2955, 2782, 2797,
     2805, 2958, 2783, 2806, 5175, 2959, 2799, 2807, 4554, 2971, 2811, 2813,
     4555, 2974, 2814, 2997, 3466, 2975, 2815, 3316, 3467, 2991, 2999, 3317,
     3008, 3003, 3005, 3636]
  , [     3009, 3006, 3319, 3010, 3012, 3007, 3325, 3011, 3013, 3326, 3509, 3014,
     3025, 3327, 3018, 3015, 3028, 3511, 3019, 3021, 3029, 3517, 3022, 3030,
     3045, 5239, 3023, 3031, 3057, 5245, 3035, 3037, 3060, 5301, 3038, 3053,
     3061, 3530, 3039, 3062, 3685, 3531, 3055, 3063, 3697, 3534, 3067, 3069,
     3700, 3535, 3070, 3569, 3701, 3547, 3071, 3572, 5003, 3550, 3565, 3573,
     5006, 3551, 3574, 3709]
  , [     5007, 3567, 3575, 3765, 5019, 3579, 3581, 6159, 5022, 3582, 3767, 5514,
     3776, 3583, 3773, 5515, 3777, 3774, 5365, 3778, 3780, 3775, 5684, 3779,
     3781, 5367, 5058, 3782, 3793, 5373, 3786, 3783, 3796, 5557, 3787, 3789,
     3797, 5066, 3790, 3798, 3813, 5067, 3791, 3799, 3825, 3978, 3803, 3805,
     3828, 3979, 3806, 3821, 3829, 3982, 3807, 3830, 6223, 3983, 3823, 3831,
     5578, 3995, 3835, 3837]
  , [     5579, 3998, 3838, 4021, 5582, 3999, 3839, 5748, 5583, 4015, 4023, 5749,
     4032, 4027, 4029, 6302, 4033, 4030, 5621, 4034, 4036, 4031, 5757, 4035,
     4037, 5623, 5813, 4038, 4049, 5629, 4042, 4039, 4052, 5815, 4043, 4045,
     4053, 5821, 4046, 4054, 4069, 6342, 4047, 4055, 4081, 6343, 4059, 4061,
     4084, 6349, 4062, 4077, 4085, 5834, 4063, 4086, 6351, 5835, 4079, 4087,
     6363, 5838, 4091, 4093]
  , [     6366, 5839, 4094, 5873, 6026, 5851, 4095, 5876, 6027, 5854, 5869, 5877,
     6030, 5855, 5878, 6558, 6031, 5871, 5879, 6559, 6043, 5883, 5885, 6575,
     6046, 5886, 6069, 6587, 6047, 5887, 6593, 6590, 6063, 6071, 6596, 6080,
     6075, 6077, 6597, 6081, 6078, 6598, 6082, 6084, 6079, 6599, 6083, 6085,
     6603, 6605, 6086, 6097, 6606, 6090, 6087, 6100, 6607, 6091, 6093, 6101,
     6619, 6094, 6102, 6117]
  , [     6622, 6095, 6103, 6129, 6623, 6107, 6109, 6132, 6639, 6110, 6125, 6133,
     6651, 6111, 6134, 7307, 6654, 6127, 6135, 6848, 6655, 6139, 6141, 6849,
     6846, 6142, 6850, 6852, 6847, 6143, 6851, 6853, 7294, 7349, 6854, 6865,
     7295, 6858, 6855, 6868, 7351, 6859, 6861, 6869, 7357, 6862, 6870, 6885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 624,
    maskSum lsU (getMask i) = i + 238 := by decide

theorem M_ok : ∀ i ∈ Finset.range 624,
    maskSum lsU (getMask i) = i + 238 := by
  intro i hi
  have hi' : i < 624 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 238 ≤ n → n ≤ 861 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 238), ?_⟩
  have h := M_ok (n - 238) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 238 ≤ n → n + 238 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 238 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 238 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (238 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781112
