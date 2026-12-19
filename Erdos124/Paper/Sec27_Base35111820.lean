import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 11, 18, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 11, 18, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `477` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·106 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35111820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 11, 18, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 106

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (11, 2),
   (5, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (11, 2),
   (5, 3), (3, 5), (18, 2), (20, 2), (5, 4),
   (3, 6), (11, 3), (3, 7), (5, 5), (18, 3),
   (3, 8), (20, 3), (11, 4), (5, 6), (3, 9),
   (3, 10), (5, 7), (18, 4), (20, 4), (11, 5),
   (3, 11), (5, 8), (3, 12), (3, 13), (11, 6),
   (18, 5), (5, 9), (20, 5), (3, 14), (5, 10),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 582 + 106 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     250, 247, 276, 251, 252, 277, 296, 253, 323, 254, 279, 298,
     255, 284, 299, 300, 285, 327, 286, 331, 302, 287, 308, 303,
     312, 309, 339, 310, 335, 314, 311, 360, 315, 316, 346, 343,
     317, 347, 318, 363, 364, 319, 428, 350, 455, 366, 351, 372,
     367, 376, 373, 440, 374, 467, 378, 375, 442, 379, 380, 443,
     444, 381, 471, 382]
  , [     475, 446, 383, 492, 447, 570, 478, 616, 494, 479, 500, 495,
     504, 501, 574, 502, 620, 506, 503, 606, 507, 508, 607, 628,
     509, 632, 510, 696, 630, 511, 634, 631, 698, 635, 636, 699,
     700, 637, 727, 638, 731, 702, 639, 748, 703, 1214, 734, 1260,
     750, 735, 756, 751, 760, 757, 1268, 758, 1272, 762, 759, 788,
     763, 764, 789, 808]
  , [     765, 835, 766, 791, 810, 767, 796, 811, 812, 797, 839, 798,
     843, 814, 799, 820, 815, 824, 821, 851, 822, 847, 826, 823,
     872, 827, 828, 858, 855, 829, 859, 830, 875, 876, 831, 940,
     862, 967, 878, 863, 884, 879, 888, 885, 952, 886, 979, 890,
     887, 954, 891, 892, 955, 956, 893, 983, 894, 987, 958, 895,
     1004, 959, 1470, 990]
  , [     1516, 1006, 991, 1012, 1007, 1016, 1013, 1524, 1014, 1528, 1018, 1015,
     1526, 1019, 1020, 1527, 1630, 1021, 1532, 1022, 1652, 1533, 1023, 1534,
     1720, 1654, 1535, 1658, 1655, 1722, 1659, 1660, 1723, 1724, 1661, 1751,
     1662, 1755, 1726, 1663, 1772, 1727, 2286, 1758, 2292, 1774, 1759, 1780,
     1775, 1784, 1781, 2298, 1782, 2324, 1786, 1783, 1812, 1787, 1788, 1813,
     1832, 1789, 1859, 1790]
  , [     1815, 1834, 1791, 1820, 1835, 1836, 1821, 1863, 1822, 1867, 1838, 1823,
     1844, 1839, 1848, 1845, 1875, 1846, 1871, 1850, 1847, 1896, 1851, 1852,
     1882, 1879, 1853, 1883, 1854, 1899, 1900, 1855, 1964, 1886, 1991, 1902,
     1887, 1908, 1903, 1912, 1909, 1976, 1910, 2003, 1914, 1911, 1978, 1915,
     1916, 1979, 1980, 1917, 2007, 1918, 2011, 1982, 1919, 2028, 1983, 2542,
     2014, 2548, 2030, 2015]
  , [     2036, 2031, 2040, 2037, 2554, 2038, 2654, 2042, 2039, 2655, 2043, 2044,
     2680, 2558, 2045, 2678, 2046, 2682, 2679, 2047, 2683, 2684, 2747, 2748,
     2685, 2775, 2686, 2779, 2750, 2687, 2796, 2751, 3262, 2782, 3308, 2798,
     2783, 2804, 2799, 2808, 2805, 3316, 2806, 3320, 2810, 2807, 2836, 2811,
     2812, 2837, 2856, 2813, 2883, 2814, 2839, 2858, 2815, 2844, 2859, 2860,
     2845, 2887, 2846, 2891]
  , [     2862, 2847, 2868, 2863, 2872, 2869, 2899, 2870, 2895, 2874, 2871, 2920,
     2875, 2876, 2906, 2903, 2877, 2907, 2878, 2923, 2924, 2879, 2988, 2910,
     3015, 2926, 2911, 2932, 2927, 2936, 2933, 3000, 2934, 3027, 2938, 2935,
     3002, 2939, 2940, 3003, 3004, 2941, 3031, 2942, 3035, 3006, 2943, 3052,
     3007, 3518, 3038, 3564, 3054, 3039, 3060, 3055, 3064, 3061, 3572, 3062,
     3576, 3066, 3063, 3574]
  , [     3067, 3068, 3575, 3678, 3069, 3580, 3070, 3700, 3581, 3071, 3582, 3768,
     3702, 3583, 3706, 3703, 3770, 3707, 3708, 3771, 3772, 3709, 3799, 3710,
     3803, 3774, 3711, 3820, 3775]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 477,
    maskSum lsU (getMask i) = i + 106 := by decide

theorem M_ok : ∀ i ∈ Finset.range 477,
    maskSum lsU (getMask i) = i + 106 := by
  intro i hi
  have hi' : i < 477 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 106 ≤ n → n ≤ 582 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 106), ?_⟩
  have h := M_ok (n - 106) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 106 ≤ n → n + 106 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 106 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 106 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (106 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35111820
