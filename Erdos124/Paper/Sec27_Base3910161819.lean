import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 16, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 16, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `371` entries for the `13` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·251 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3910161819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 16, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 251

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (16, 1),
   (18, 1), (19, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (16, 1),
   (18, 1), (19, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5), (16, 2), (18, 2), (19, 2),
   (3, 6), (9, 3), (10, 3), (3, 7), (16, 3),
   (18, 3), (3, 8), (9, 4), (19, 3), (10, 4),
   (3, 9), (3, 10), (9, 5), (16, 4), (10, 5),
   (18, 4), (19, 4), (3, 11), (3, 12), (9, 6),
   (10, 6), (16, 5), (3, 13), (18, 5), (19, 5),
   (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 621 + 251 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     958, 990, 1402, 959, 991, 1403, 1007, 1487, 2064, 1014, 1018, 1406,
     1015, 1019, 1407, 1511, 1515, 2066, 2072, 1022, 1502, 1800, 1023, 1503,
     1801, 1519, 2070, 1808, 1526, 1530, 1802, 1527, 1531, 1803, 4121, 2098,
     1810, 1816, 1534, 1806, 1817, 1535, 1807, 1865, 2102, 1814, 1818, 1830,
     1815, 1819, 1831, 1835, 1867, 2198, 1842, 1822, 1880, 1838, 1823, 1881,
     1839, 1871, 2226, 1846]
  , [     1850, 1882, 1847, 1851, 1883, 1895, 1899, 2230, 1942, 1854, 1886, 1943,
     1855, 1887, 1963, 1903, 4219, 1970, 1910, 1914, 1966, 1911, 1915, 1967,
     1999, 2320, 1974, 1978, 1918, 1975, 1979, 1919, 2023, 2027, 2322, 2328,
     1982, 2014, 2329, 1983, 2015, 2377, 2031, 2326, 2330, 2038, 2042, 2331,
     2039, 2043, 2379, 4377, 2354, 2334, 2392, 2046, 2335, 2393, 2047, 2383,
     3145, 2358, 2362, 2394]
  , [     2359, 2363, 2395, 2407, 2411, 3147, 2454, 2366, 2398, 2455, 2367, 2399,
     2475, 2415, 3151, 2482, 2422, 2426, 2478, 2423, 2427, 2479, 2511, 3179,
     2486, 2490, 2430, 2487, 2491, 2431, 2535, 2539, 3183, 4475, 2494, 2526,
     2824, 2495, 2527, 2825, 2543, 3279, 2832, 2550, 2554, 2826, 2551, 2555,
     2827, 3303, 3307, 2834, 2840, 2558, 2830, 2841, 2559, 2831, 2889, 3311,
     2838, 2842, 2854, 2839]
  , [     2843, 2855, 2859, 2891, 4889, 2866, 2846, 2904, 2862, 2847, 2905, 2863,
     2895, 3401, 2870, 2874, 2906, 2871, 2875, 2907, 2919, 2923, 3403, 2966,
     2878, 2910, 2967, 2879, 2911, 2987, 2927, 3407, 2994, 2934, 2938, 2990,
     2935, 2939, 2991, 3023, 3435, 2998, 3002, 2942, 2999, 3003, 2943, 3047,
     3051, 3439, 4987, 3006, 3038, 3450, 3007, 3039, 3451, 3055, 3535, 4991,
     3062, 3066, 3454, 3063]
  , [     3067, 3455, 3559, 3563, 5087, 5499, 3070, 3550, 3848, 3071, 3551, 3849,
     3567, 5115, 3856, 3574, 3578, 3850, 3575, 3579, 3851, 5896, 5119, 3858,
     3864, 3582, 3854, 3865, 3583, 3855, 3913, 5623, 3862, 3866, 3878, 3863,
     3867, 3879, 3883, 3915, 5913, 3890, 3870, 3928, 3886, 3871, 3929, 3887,
     3919, 5915, 3894, 3898, 3930, 3895, 3899, 3931, 3943, 3947, 5919, 3990,
     3902, 3934, 3991, 3903]
  , [     3935, 4011, 3951, 5947, 4018, 3958, 3962, 4014, 3959, 3963, 4015, 4047,
     5951, 4022, 4026, 3966, 4023, 4027, 3967, 4071, 4075, 6007, 6011, 4030,
     4062, 6416, 4031, 4063, 6014, 4079, 6075, 6015, 4086, 4090, 6418, 4087,
     4091, 6110, 6425, 6079, 6111, 6473, 4094, 6422, 6426, 4095, 6138, 6427,
     6135, 6139, 6475]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 371,
    maskSum lsU (getMask i) = i + 251 := by decide

theorem M_ok : ∀ i ∈ Finset.range 371,
    maskSum lsU (getMask i) = i + 251 := by
  intro i hi
  have hi' : i < 371 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 251 ≤ n → n ≤ 621 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 251), ?_⟩
  have h := M_ok (n - 251) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 251 ≤ n → n + 251 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 251 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 251 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (251 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3910161819
