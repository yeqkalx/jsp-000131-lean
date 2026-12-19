import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 11, 16, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 11, 16, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `479` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·104 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35111620

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 11, 16, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 104

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (16, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (11, 2),
   (5, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (16, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (11, 2),
   (5, 3), (3, 5), (16, 2), (20, 2), (5, 4),
   (3, 6), (11, 3), (3, 7), (5, 5), (16, 3),
   (3, 8), (20, 3), (11, 4), (5, 6), (3, 9),
   (3, 10), (16, 4), (5, 7), (20, 4), (11, 5),
   (3, 11), (5, 8), (3, 12), (16, 5), (3, 13),
   (11, 6), (5, 9), (20, 5), (3, 14), (5, 10),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 582 + 104 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     250, 247, 270, 251, 252, 271, 292, 253, 296, 254, 279, 294,
     255, 284, 295, 392, 285, 300, 286, 327, 301, 287, 302, 338,
     312, 303, 339, 310, 403, 314, 311, 356, 315, 316, 346, 343,
     317, 347, 318, 359, 412, 319, 364, 350, 428, 365, 351, 366,
     415, 376, 367, 440, 374, 467, 378, 375, 442, 379, 380, 443,
     444, 381, 471, 382]
  , [     475, 446, 383, 566, 447, 492, 478, 612, 493, 479, 494, 599,
     504, 495, 574, 502, 668, 506, 503, 606, 507, 508, 607, 622,
     509, 632, 510, 696, 630, 511, 634, 631, 698, 635, 636, 699,
     700, 637, 727, 638, 731, 702, 639, 772, 703, 748, 734, 1284,
     749, 735, 750, 775, 760, 751, 780, 758, 1272, 762, 759, 782,
     763, 764, 783, 804]
  , [     765, 808, 766, 791, 806, 767, 796, 807, 904, 797, 812, 798,
     839, 813, 799, 814, 850, 824, 815, 851, 822, 915, 826, 823,
     868, 827, 828, 858, 855, 829, 859, 830, 871, 924, 831, 876,
     862, 940, 877, 863, 878, 927, 888, 879, 952, 886, 979, 890,
     887, 954, 891, 892, 955, 956, 893, 983, 894, 987, 958, 895,
     1406, 959, 1004, 990]
  , [     1590, 1005, 991, 1006, 1636, 1016, 1007, 1518, 1014, 1528, 1018, 1015,
     1526, 1019, 1020, 1527, 1630, 1021, 1532, 1022, 1646, 1533, 1023, 1534,
     1720, 1654, 1535, 1658, 1655, 1722, 1659, 1660, 1723, 1724, 1661, 1751,
     1662, 1755, 1726, 1663, 1796, 1727, 1772, 1758, 2286, 1773, 1759, 1774,
     1799, 1784, 1775, 1804, 1782, 2318, 1786, 1783, 1806, 1787, 1788, 1807,
     1828, 1789, 1832, 1790]
  , [     1815, 1830, 1791, 1820, 1831, 1928, 1821, 1836, 1822, 1863, 1837, 1823,
     1838, 1874, 1848, 1839, 1875, 1846, 1939, 1850, 1847, 1892, 1851, 1852,
     1882, 1879, 1853, 1883, 1854, 1895, 1948, 1855, 1900, 1886, 1964, 1901,
     1887, 1902, 1951, 1912, 1903, 1976, 1910, 2003, 1914, 1911, 1978, 1915,
     1916, 1979, 1980, 1917, 2007, 1918, 2011, 1982, 1919, 2526, 1983, 2028,
     2014, 2542, 2029, 2015]
  , [     2030, 2622, 2040, 2031, 2554, 2038, 2654, 2042, 2039, 2655, 2043, 2044,
     2680, 2558, 2045, 2678, 2046, 2682, 2679, 2047, 2683, 2684, 2747, 2748,
     2685, 2775, 2686, 2779, 2750, 2687, 2820, 2751, 2796, 2782, 3332, 2797,
     2783, 2798, 2823, 2808, 2799, 2828, 2806, 3320, 2810, 2807, 2830, 2811,
     2812, 2831, 2852, 2813, 2856, 2814, 2839, 2854, 2815, 2844, 2855, 2952,
     2845, 2860, 2846, 2887]
  , [     2861, 2847, 2862, 2898, 2872, 2863, 2899, 2870, 2963, 2874, 2871, 2916,
     2875, 2876, 2906, 2903, 2877, 2907, 2878, 2919, 2972, 2879, 2924, 2910,
     2988, 2925, 2911, 2926, 2975, 2936, 2927, 3000, 2934, 3027, 2938, 2935,
     3002, 2939, 2940, 3003, 3004, 2941, 3031, 2942, 3035, 3006, 2943, 3454,
     3007, 3052, 3038, 3638, 3053, 3039, 3054, 3684, 3064, 3055, 3566, 3062,
     3576, 3066, 3063, 3574]
  , [     3067, 3068, 3575, 3678, 3069, 3580, 3070, 3694, 3581, 3071, 3582, 3768,
     3702, 3583, 3706, 3703, 3770, 3707, 3708, 3771, 3772, 3709, 3799, 3710,
     3803, 3774, 3711, 3844, 3775, 3820, 3806]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 479,
    maskSum lsU (getMask i) = i + 104 := by decide

theorem M_ok : ∀ i ∈ Finset.range 479,
    maskSum lsU (getMask i) = i + 104 := by
  intro i hi
  have hi' : i < 479 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 104 ≤ n → n ≤ 582 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 104), ?_⟩
  have h := M_ok (n - 104) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 104 ≤ n → n + 104 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 104 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 104 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (104 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35111620
