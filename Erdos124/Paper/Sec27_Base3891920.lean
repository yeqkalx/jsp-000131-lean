import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `516` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·405 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 405

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (19, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (19, 2), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (19, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (19, 2), (20, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (8, 4), (3, 8), (9, 4),
   (19, 3), (20, 3), (3, 9), (8, 5), (3, 10),
   (9, 5), (19, 4), (20, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (3, 13), (8, 7), (19, 5),
   (20, 5), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 920 + 405 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1414, 1420, 1398, 1404, 1421, 1399, 1405, 2101, 1794, 1422, 1426, 1406,
     1423, 1427, 1407, 1445, 2109, 1798, 1474, 1430, 1436, 1452, 1431, 1437,
     1453, 1457, 1806, 1478, 1438, 1454, 1458, 1439, 1455, 1459, 1461, 1858,
     1486, 1490, 1492, 1462, 1468, 1493, 1463, 1469, 1862, 1822, 1494, 1500,
     1470, 1495, 1501, 1471, 1521, 1870, 1874, 1502, 1518, 1522, 1503, 1519,
     1523, 1525, 2225, 1878]
  , [     1884, 1854, 1526, 1532, 1855, 1527, 1533, 2229, 1886, 1902, 1906, 1534,
     1903, 1907, 1535, 2231, 2237, 1926, 1932, 1910, 1916, 1933, 1911, 1917,
     2239, 2289, 1934, 1938, 1918, 1935, 1939, 1919, 1957, 2291, 2293, 1986,
     1942, 1948, 1964, 1943, 1949, 1965, 1969, 2301, 1990, 1950, 1966, 1970,
     1951, 1967, 1971, 1973, 4284, 1998, 2002, 2004, 1974, 1980, 2005, 1975,
     1981, 4311, 2818, 2006]
  , [     2012, 1982, 2007, 2013, 1983, 2033, 4319, 2822, 2014, 2030, 2034, 2015,
     2031, 2035, 2037, 2481, 2830, 2502, 2462, 2038, 2044, 2463, 2039, 2045,
     2485, 2882, 2510, 2514, 2046, 2486, 2492, 2047, 2487, 2493, 2886, 2846,
     2518, 2524, 2494, 2519, 2525, 2495, 2545, 2894, 2898, 2526, 2542, 2546,
     2527, 2543, 2547, 2549, 4509, 2902, 2908, 2878, 2550, 2556, 2879, 2551,
     2557, 4527, 2910, 2926]
  , [     2930, 2558, 2927, 2931, 2559, 4540, 4565, 2950, 2956, 2934, 2940, 2957,
     2935, 2941, 4567, 3074, 2958, 2962, 2942, 2959, 2963, 2943, 2981, 4575,
     3078, 3010, 2966, 2972, 2988, 2967, 2973, 2989, 2993, 3086, 3014, 2974,
     2990, 2994, 2975, 2991, 2995, 2997, 3138, 3022, 3026, 3028, 2998, 3004,
     3029, 2999, 3005, 3142, 3102, 3030, 3036, 3006, 3031, 3037, 3007, 3057,
     3150, 3154, 3038, 3054]
  , [     3058, 3039, 3055, 3059, 3061, 5021, 3158, 3164, 3134, 3062, 3068, 3135,
     3063, 3069, 5039, 3166, 3182, 3186, 3070, 3183, 3187, 3071, 5052, 5077,
     3206, 3212, 3190, 3196, 3213, 3191, 3197, 5079, 3330, 3214, 3218, 3198,
     3215, 3219, 3199, 3237, 5087, 3334, 3266, 3222, 3228, 3244, 3223, 3229,
     3245, 3249, 3342, 3270, 3230, 3246, 3250, 3231, 3247, 3251, 3253, 3394,
     3278, 3282, 3284, 3254]
  , [     3260, 3285, 3255, 3261, 3398, 3358, 3286, 3292, 3262, 3287, 3293, 3263,
     3313, 3406, 3410, 3294, 3310, 3314, 3295, 3311, 3315, 3317, 5277, 3414,
     3420, 3390, 3318, 3324, 3391, 3319, 3325, 5295, 3422, 3438, 3442, 3326,
     3439, 3443, 3327, 5308, 5333, 3462, 3468, 3446, 3452, 3469, 3447, 3453,
     5335, 3842, 3470, 3474, 3454, 3471, 3475, 3455, 3493, 5343, 3846, 3522,
     3478, 3484, 3500, 3479]
  , [     3485, 3501, 3505, 3854, 3526, 3486, 3502, 3506, 3487, 3503, 3507, 3509,
     3906, 3534, 3538, 3540, 3510, 3516, 3541, 3511, 3517, 3910, 3870, 3542,
     3548, 3518, 3543, 3549, 3519, 3569, 3918, 3922, 3550, 3566, 3570, 3551,
     3567, 3571, 3573, 5533, 3926, 3932, 3902, 3574, 3580, 3903, 3575, 3581,
     5551, 3934, 3950, 3954, 3582, 3951, 3955, 3583, 5564, 5589, 3974, 3980,
     3958, 3964, 3981, 3959]
  , [     3965, 5591, 5597, 3982, 3986, 3966, 3983, 3987, 3967, 4005, 5599, 5615,
     4034, 3990, 3996, 4012, 3991, 3997, 4013, 4017, 5951, 4038, 3998, 4014,
     4018, 3999, 4015, 4019, 4021, 6003, 4046, 4050, 4052, 4022, 4028, 4053,
     4023, 4029, 6007, 6013, 4054, 4060, 4030, 4055, 4061, 4031, 4081, 6015,
     6053, 4062, 4078, 4082, 4063, 4079, 4083, 4085, 6045, 6061, 6065, 6397,
     4086, 4092, 6062, 4087]
  , [     4093, 6063, 6067, 6069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 516,
    maskSum lsU (getMask i) = i + 405 := by decide

theorem M_ok : ∀ i ∈ Finset.range 516,
    maskSum lsU (getMask i) = i + 405 := by
  intro i hi
  have hi' : i < 516 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 405 ≤ n → n ≤ 920 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 405), ?_⟩
  have h := M_ok (n - 405) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 405 ≤ n → n + 405 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 405 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 405 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (405 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891920
