import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `467` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·132 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35712

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 132

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (12, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (12, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (12, 2), (3, 5), (7, 3), (5, 4), (3, 6),
   (12, 3), (3, 7), (7, 4), (5, 5), (3, 8),
   (5, 6), (7, 5), (3, 9), (12, 4), (3, 10),
   (5, 7), (7, 6), (3, 11), (12, 5), (5, 8),
   (3, 12), (7, 7), (3, 13), (5, 9), (12, 6),
   (3, 14), (7, 8), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 598 + 132 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     253, 311, 254, 315, 348, 255, 354, 318, 356, 350, 319, 357,
     351, 358, 396, 362, 359, 364, 363, 398, 365, 371, 366, 373,
     410, 367, 412, 378, 375, 380, 379, 414, 381, 421, 382, 422,
     588, 383, 423, 428, 427, 460, 429, 435, 430, 437, 462, 431,
     604, 442, 439, 444, 443, 476, 445, 482, 446, 484, 478, 447,
     485, 479, 486, 654]
  , [     490, 487, 492, 491, 666, 493, 499, 494, 501, 636, 495, 670,
     506, 503, 508, 507, 1132, 509, 679, 510, 683, 716, 511, 691,
     686, 693, 718, 687, 1148, 698, 695, 700, 699, 732, 701, 738,
     702, 740, 734, 703, 741, 735, 742, 798, 746, 743, 748, 747,
     1210, 749, 755, 750, 757, 844, 751, 819, 762, 759, 764, 763,
     1247, 765, 823, 766]
  , [     827, 860, 767, 866, 830, 868, 862, 831, 869, 863, 870, 908,
     874, 871, 876, 875, 910, 877, 883, 878, 885, 922, 879, 924,
     890, 887, 892, 891, 926, 893, 933, 894, 934, 1388, 895, 935,
     940, 939, 972, 941, 947, 942, 949, 974, 943, 1404, 954, 951,
     956, 955, 988, 957, 994, 958, 996, 990, 959, 997, 991, 998,
     1454, 1002, 999, 1004]
  , [     1003, 1466, 1005, 1011, 1006, 1013, 1469, 1007, 1470, 1018, 1015, 1020,
     1019, 1503, 1021, 1678, 1022, 1511, 1516, 1023, 1690, 1517, 1523, 1518,
     1525, 1660, 1519, 1694, 1530, 1527, 1532, 1531, 2278, 1533, 1703, 1534,
     1707, 1740, 1535, 1715, 1710, 1717, 1742, 1711, 2287, 1722, 1719, 1724,
     1723, 1756, 1725, 1762, 1726, 1764, 1758, 1727, 1765, 1759, 1766, 1822,
     1770, 1767, 1772, 1771]
  , [     2406, 1773, 1779, 1774, 1781, 1868, 1775, 1843, 1786, 1783, 1788, 1787,
     2415, 1789, 1847, 1790, 1851, 1884, 1791, 1890, 1854, 1892, 1886, 1855,
     1893, 1887, 1894, 1932, 1898, 1895, 1900, 1899, 1934, 1901, 1907, 1902,
     1909, 1946, 1903, 1948, 1914, 1911, 1916, 1915, 1950, 1917, 1957, 1918,
     1958, 2534, 1919, 1959, 1964, 1963, 1996, 1965, 1971, 1966, 1973, 1998,
     1967, 2543, 1978, 1975]
  , [     1980, 1979, 2012, 1981, 2018, 1982, 2020, 2014, 1983, 2021, 2015, 2022,
     2741, 2026, 2023, 2028, 2027, 2743, 2029, 2035, 2030, 2037, 2786, 2031,
     2788, 2042, 2039, 2044, 2043, 2790, 2045, 2794, 2046, 2796, 2795, 2047,
     2797, 2803, 2798, 2805, 2892, 2799, 2867, 2810, 2807, 2812, 2811, 3295,
     2813, 2871, 2814, 2875, 2908, 2815, 2914, 2878, 2916, 2910, 2879, 2917,
     2911, 2918, 2956, 2922]
  , [     2919, 2924, 2923, 2958, 2925, 2931, 2926, 2933, 2970, 2927, 2972, 2938,
     2935, 2940, 2939, 2974, 2941, 2981, 2942, 2982, 3436, 2943, 2983, 2988,
     2987, 3020, 2989, 2995, 2990, 2997, 3022, 2991, 3452, 3002, 2999, 3004,
     3003, 3036, 3005, 3042, 3006, 3044, 3038, 3007, 3045, 3039, 3046, 3502,
     3050, 3047, 3052, 3051, 3514, 3053, 3059, 3054, 3061, 3517, 3055, 3518,
     3066, 3063, 3068, 3067]
  , [     3551, 3069, 3726, 3070, 3559, 3564, 3071, 3738, 3565, 3571, 3566, 3573,
     3708, 3567, 3742, 3578, 3575, 3580, 3579]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 467,
    maskSum lsU (getMask i) = i + 132 := by decide

theorem M_ok : ∀ i ∈ Finset.range 467,
    maskSum lsU (getMask i) = i + 132 := by
  intro i hi
  have hi' : i < 467 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 132 ≤ n → n ≤ 598 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 132), ?_⟩
  have h := M_ok (n - 132) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 132 ≤ n → n + 132 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 132 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 132 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (132 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 5, 7, 12}`. -/
def D₁ : Finset ℕ := {3, 5, 7, 12}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 133 / 132 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 661 / 132 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base35712
