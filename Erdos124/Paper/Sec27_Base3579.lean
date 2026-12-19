import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 9}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 9}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `439` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·113 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3579

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 9}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 113

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (9, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (9, 2),
   (5, 3), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (9, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (9, 2),
   (5, 3), (3, 5), (7, 3), (5, 4), (3, 6),
   (9, 3), (3, 7), (7, 4), (5, 5), (3, 8),
   (9, 4), (5, 6), (7, 5), (3, 9), (3, 10),
   (9, 5), (5, 7), (7, 6), (3, 11), (5, 8),
   (3, 12), (9, 6), (7, 7), (3, 13), (5, 9),
   (3, 14), (9, 7), (7, 8), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 551 + 113 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     230, 287, 234, 231, 236, 235, 248, 237, 295, 238, 299, 250,
     239, 252, 251, 1025, 253, 303, 254, 315, 348, 255, 386, 318,
     388, 350, 319, 356, 351, 360, 357, 394, 358, 396, 362, 359,
     364, 363, 376, 365, 410, 366, 412, 378, 367, 380, 379, 414,
     381, 420, 382, 424, 421, 383, 422, 1080, 426, 423, 428, 427,
     440, 429, 472, 430]
  , [     775, 442, 431, 444, 443, 476, 445, 1124, 446, 783, 478, 447,
     484, 479, 488, 485, 1132, 486, 799, 490, 487, 492, 491, 504,
     493, 807, 494, 811, 506, 495, 508, 507, 1189, 509, 815, 510,
     827, 860, 511, 898, 830, 900, 862, 831, 868, 863, 872, 869,
     906, 870, 908, 874, 871, 876, 875, 888, 877, 922, 878, 924,
     890, 879, 892, 891]
  , [     926, 893, 932, 894, 936, 933, 895, 934, 1274, 938, 935, 940,
     939, 952, 941, 984, 942, 1372, 954, 943, 956, 955, 988, 957,
     1380, 958, 1384, 990, 959, 996, 991, 1000, 997, 1388, 998, 1400,
     1002, 999, 1004, 1003, 1016, 1005, 1404, 1006, 1438, 1018, 1007, 1020,
     1019, 1445, 1021, 1446, 1022, 1450, 1447, 1023, 1451, 1464, 1453, 1496,
     1454, 1799, 1466, 1455]
  , [     1468, 1467, 1500, 1469, 2154, 1470, 1807, 1502, 1471, 1508, 1503, 1512,
     1509, 2170, 1510, 1823, 1514, 1511, 1516, 1515, 1528, 1517, 1831, 1518,
     1835, 1530, 1519, 1532, 1531, 2219, 1533, 1839, 1534, 1851, 1884, 1535,
     1922, 1854, 1924, 1886, 1855, 1892, 1887, 1896, 1893, 1930, 1894, 1932,
     1898, 1895, 1900, 1899, 1912, 1901, 1946, 1902, 1948, 1914, 1903, 1916,
     1915, 1950, 1917, 1956]
  , [     1918, 1960, 1957, 1919, 1958, 2302, 1962, 1959, 1964, 1963, 1976, 1965,
     2008, 1966, 2404, 1978, 1967, 1980, 1979, 2012, 1981, 2410, 1982, 2412,
     2014, 1983, 2020, 2015, 2024, 2021, 2426, 2022, 2428, 2026, 2023, 2028,
     2027, 2040, 2029, 2469, 2030, 2470, 2042, 2031, 2044, 2043, 2475, 2045,
     2477, 2046, 2478, 2823, 2047, 2479, 2492, 2491, 2524, 2493, 3172, 2494,
     2831, 2526, 2495, 2532]
  , [     2527, 2536, 2533, 3180, 2534, 2847, 2538, 2535, 2540, 2539, 2552, 2541,
     2855, 2542, 2859, 2554, 2543, 2556, 2555, 3237, 2557, 2863, 2558, 2875,
     2908, 2559, 2946, 2878, 2948, 2910, 2879, 2916, 2911, 2920, 2917, 2954,
     2918, 2956, 2922, 2919, 2924, 2923, 2936, 2925, 2970, 2926, 2972, 2938,
     2927, 2940, 2939, 2974, 2941, 2980, 2942, 2984, 2981, 2943, 2982, 3322,
     2986, 2983, 2988, 2987]
  , [     3000, 2989, 3032, 2990, 3420, 3002, 2991, 3004, 3003, 3036, 3005, 3428,
     3006, 3432, 3038, 3007, 3044, 3039, 3048, 3045, 3436, 3046, 3448, 3050,
     3047, 3052, 3051, 3064, 3053, 3452, 3054, 3486, 3066, 3055, 3068, 3067,
     3493, 3069, 3494, 3070, 3498, 3495, 3071, 3499, 3512, 3501, 3544, 3502,
     3847, 3514, 3503, 3516, 3515, 3548, 3517]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 439,
    maskSum lsU (getMask i) = i + 113 := by decide

theorem M_ok : ∀ i ∈ Finset.range 439,
    maskSum lsU (getMask i) = i + 113 := by
  intro i hi
  have hi' : i < 439 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 113 ≤ n → n ≤ 551 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 113), ?_⟩
  have h := M_ok (n - 113) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 113 ≤ n → n + 113 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 113 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 113 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (113 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 5, 7, 9}`. -/
def D₁ : Finset ℕ := {3, 5, 7, 9}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 25 / 24 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 121 / 24 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base3579
