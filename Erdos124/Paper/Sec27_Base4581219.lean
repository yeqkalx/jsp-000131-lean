import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 12, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 12, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `560` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·272 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581219

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 12, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 272

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (4, 4), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (4, 4), (19, 2), (8, 3), (5, 4),
   (4, 5), (12, 3), (5, 5), (4, 6), (8, 4),
   (19, 3), (5, 6), (4, 7), (12, 4), (8, 5),
   (4, 8), (5, 7), (19, 4), (12, 5), (4, 9),
   (8, 6), (5, 8), (4, 10), (5, 9), (8, 7),
   (19, 5), (12, 6), (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 831 + 272 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     928, 765, 766, 2080, 929, 909, 767, 2081, 932, 917, 911, 962,
     933, 921, 919, 963, 937, 924, 923, 966, 940, 925, 926, 967,
     941, 942, 927, 971, 949, 943, 973, 974, 953, 951, 981, 975,
     956, 955, 985, 983, 957, 958, 988, 987, 1454, 959, 989, 990,
     1455, 1005, 1006, 991, 1463, 1013, 1007, 1468, 1467, 1017, 1015, 1469,
     1470, 1020, 1019, 1630]
  , [     1471, 1021, 1022, 1631, 1517, 1518, 1023, 2209, 1525, 1519, 1655, 2212,
     1529, 1527, 1659, 2213, 1532, 1531, 1662, 2217, 1533, 1534, 1663, 2220,
     1700, 1535, 1679, 1730, 1701, 1689, 1687, 1731, 1705, 1692, 1691, 1734,
     1708, 1693, 1694, 1735, 1709, 1710, 1695, 1739, 1717, 1711, 1741, 1742,
     1721, 1719, 1749, 1743, 1724, 1723, 1753, 1751, 1725, 1726, 1756, 1755,
     2297, 1727, 1757, 1758]
  , [     2300, 1773, 1774, 1759, 2301, 1781, 1775, 2465, 2445, 1785, 1783, 2468,
     2453, 1788, 1787, 2469, 1952, 1789, 1790, 2473, 1953, 1933, 1791, 2476,
     1956, 1941, 1935, 1986, 1957, 1945, 1943, 1987, 1961, 1948, 1947, 1990,
     1964, 1949, 1950, 1991, 1965, 1966, 1951, 1995, 1973, 1967, 1997, 1998,
     1977, 1975, 2005, 1999, 1980, 1979, 2009, 2007, 1981, 1982, 2012, 2011,
     2553, 1983, 2013, 2014]
  , [     2556, 2029, 2030, 2015, 2557, 2037, 2031, 4299, 2724, 2041, 2039, 2754,
     2725, 2044, 2043, 2755, 2729, 2045, 2046, 2758, 2732, 2717, 2047, 2759,
     2733, 2734, 2719, 2763, 2741, 2735, 2765, 2766, 2745, 2743, 2773, 2767,
     2748, 2747, 2777, 2775, 2749, 2750, 2780, 2779, 3246, 2751, 2781, 2782,
     3247, 2797, 2798, 2783, 3255, 2805, 2799, 3260, 3259, 2809, 2807, 3261,
     3262, 2812, 2811, 4550]
  , [     2976, 2813, 2814, 4551, 2977, 2957, 2815, 4555, 2980, 2965, 2959, 3010,
     2981, 2969, 2967, 3011, 2985, 2972, 2971, 3014, 2988, 2973, 2974, 3015,
     2989, 2990, 2975, 3019, 2997, 2991, 3021, 3022, 3001, 2999, 3029, 3023,
     3004, 3003, 3033, 3031, 3005, 3006, 3036, 3035, 3502, 3007, 3037, 3038,
     3503, 3053, 3054, 3039, 3511, 3061, 3055, 3516, 3515, 3065, 3063, 3517,
     3518, 3068, 3067, 3678]
  , [     3519, 3069, 3070, 3679, 3565, 3566, 3071, 4813, 3573, 3567, 3703, 4821,
     3577, 3575, 3707, 4825, 3580, 3579, 3710, 4828, 3581, 3582, 3711, 4829,
     3748, 3583, 3727, 3778, 3749, 3737, 3735, 3779, 3753, 3740, 3739, 3782,
     3756, 3741, 3742, 3783, 3757, 3758, 3743, 3787, 3765, 3759, 3789, 3790,
     3769, 3767, 3797, 3791, 3772, 3771, 3801, 3799, 3773, 3774, 3804, 3803,
     5062, 3775, 3805, 3806]
  , [     5063, 3821, 3822, 3807, 5067, 3829, 3823, 5069, 5070, 3833, 3831, 5077,
     5071, 3836, 3835, 5081, 4000, 3837, 3838, 5084, 4001, 3981, 3839, 5085,
     4004, 3989, 3983, 4034, 4005, 3993, 3991, 4035, 4009, 3996, 3995, 4038,
     4012, 3997, 3998, 4039, 4013, 4014, 3999, 4043, 4021, 4015, 4045, 4046,
     4025, 4023, 4053, 4047, 4028, 4027, 4057, 4055, 4029, 4030, 4060, 4059,
     6313, 4031, 4061, 4062]
  , [     6316, 4077, 4078, 4063, 5826, 4085, 4079, 5783, 5827, 4089, 4087, 5787,
     5830, 4092, 4091, 5790, 5831, 4093, 4094, 5791, 5835, 5813, 4095, 5837,
     5838, 5817, 5815, 5845, 5839, 5820, 5819, 5849, 5847, 5821, 5822, 5852,
     5851, 6393, 5823, 5853, 5854, 6396, 5869, 5870, 5855, 6397, 5877, 5871,
     6561, 6541, 5881, 5879, 6564, 6549, 5884, 5883, 6565, 6048, 5885, 5886,
     6569, 6049, 6029, 5887]
  , [     6572, 6052, 6037, 6031, 6082, 6053, 6041, 6039, 6083, 6057, 6044, 6043,
     6086, 6060, 6045, 6046, 6087, 6061, 6062, 6047, 6091, 6069, 6063, 6093,
     6094, 6073, 6071, 6101, 6095, 6076, 6075, 6105, 6103, 6077, 6078, 6108,
     6107, 6649, 6079, 6109, 6110, 6652, 6125, 6126, 6111, 6653, 6133, 6127]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 560,
    maskSum lsU (getMask i) = i + 272 := by decide

theorem M_ok : ∀ i ∈ Finset.range 560,
    maskSum lsU (getMask i) = i + 272 := by
  intro i hi
  have hi' : i < 560 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 272 ≤ n → n ≤ 831 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 272), ?_⟩
  have h := M_ok (n - 272) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 272 ≤ n → n + 272 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 272 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 272 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (272 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581219
