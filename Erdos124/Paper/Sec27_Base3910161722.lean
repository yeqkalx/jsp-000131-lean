import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 16, 17, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 16, 17, 22}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `407` entries for the `12` smallest labels of the row; the remaining
`36` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·106 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3910161722

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 16, 17, 22}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 106

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (16, 1),
   (17, 1), (22, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (16, 1),
   (17, 1), (22, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5), (16, 2), (17, 2), (22, 2),
   (3, 6), (9, 3), (10, 3), (3, 7), (16, 3),
   (17, 3), (3, 8), (9, 4), (10, 4), (22, 3),
   (3, 9), (3, 10), (9, 5), (16, 4), (17, 4),
   (10, 5), (3, 11), (22, 4), (3, 12), (9, 6),
   (10, 6), (16, 5), (17, 5), (3, 13), (3, 14),
   (9, 7), (22, 5), (10, 7), (3, 15), (16, 6),
   (17, 6), (3, 16), (9, 8)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 512 + 106 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     274, 280, 296, 270, 254, 297, 271, 255, 304, 278, 282, 298,
     279, 283, 299, 326, 330, 306, 312, 286, 302, 313, 287, 303,
     360, 334, 310, 314, 335, 311, 315, 342, 346, 362, 343, 347,
     318, 410, 426, 319, 376, 350, 366, 377, 351, 367, 414, 430,
     374, 378, 431, 375, 379, 438, 442, 463, 439, 443, 382, 474,
     490, 383, 475, 446]
  , [     1135, 770, 447, 504, 478, 494, 505, 479, 495, 800, 774, 502,
     506, 775, 503, 507, 1151, 786, 792, 808, 782, 510, 809, 783,
     511, 816, 790, 794, 810, 791, 795, 811, 838, 842, 818, 824,
     798, 814, 825, 799, 815, 872, 846, 822, 826, 847, 823, 827,
     854, 858, 874, 855, 859, 830, 922, 938, 831, 888, 862, 878,
     889, 863, 879, 926]
  , [     942, 886, 890, 943, 887, 891, 950, 954, 975, 951, 955, 894,
     986, 1002, 895, 987, 958, 1391, 1438, 959, 1016, 990, 1006, 1017,
     991, 1007, 1466, 1487, 1014, 1018, 1406, 1015, 1019, 1407, 1499, 1470,
     2088, 1794, 1022, 1528, 1502, 1023, 1529, 1503, 1519, 1824, 1798, 1526,
     1530, 1799, 1527, 1531, 2104, 1810, 1816, 1832, 1806, 1534, 1833, 1807,
     1535, 1840, 1814, 1818]
  , [     1834, 1815, 1819, 1835, 1862, 1866, 1842, 1848, 1822, 1838, 1849, 1823,
     1839, 1896, 1870, 1846, 1850, 1871, 1847, 1851, 1878, 1882, 1898, 1879,
     1883, 1854, 1946, 1962, 1855, 1912, 1886, 1902, 1913, 1887, 1903, 1950,
     1966, 1910, 1914, 1967, 1911, 1915, 1974, 1978, 1999, 1975, 1979, 1918,
     2010, 2026, 1919, 2011, 1982, 2344, 2318, 1983, 2040, 2014, 2030, 2041,
     2015, 2031, 2346, 2327]
  , [     2038, 2042, 2374, 2039, 2043, 2360, 2334, 2350, 2361, 2335, 2046, 2408,
     2382, 2047, 2362, 2383, 2359, 2363, 2390, 2394, 2410, 2391, 2395, 2366,
     2458, 2474, 2367, 2424, 2398, 2414, 2425, 2399, 2415, 2462, 2478, 2422,
     2426, 2479, 2423, 2427, 2486, 2490, 2511, 2487, 2491, 2430, 2522, 2538,
     2431, 2523, 2494, 3183, 2818, 2495, 2552, 2526, 2542, 2553, 2527, 2543,
     2848, 2822, 2550, 2554]
  , [     2823, 2551, 2555, 3199, 2834, 2840, 2856, 2830, 2558, 2857, 2831, 2559,
     2864, 2838, 2842, 2858, 2839, 2843, 2859, 2886, 2890, 2866, 2872, 2846,
     2862, 2873, 2847, 2863, 2920, 2894, 2870, 2874, 2895, 2871, 2875, 2902,
     2906, 2922, 2903, 2907, 2878, 2970, 2986, 2879, 2936, 2910, 2926, 2937,
     2911, 2927, 2974, 2990, 2934, 2938, 2991, 2935, 2939, 2998, 3002, 3023,
     2999, 3003, 2942, 3034]
  , [     3050, 2943, 3035, 3006, 3439, 3486, 3007, 3064, 3038, 3054, 3065, 3039,
     3055, 3514, 3535, 3062, 3066, 3454, 3063, 3067, 3455, 3547, 3518]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 407,
    maskSum lsU (getMask i) = i + 106 := by decide

theorem M_ok : ∀ i ∈ Finset.range 407,
    maskSum lsU (getMask i) = i + 106 := by
  intro i hi
  have hi' : i < 407 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 106 ≤ n → n ≤ 512 → ∃ m, maskSum lsU m = n := by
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
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3910161722
