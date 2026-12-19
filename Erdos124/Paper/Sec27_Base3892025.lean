import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 20, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 20, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `661` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·411 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3892025

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 20, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 411

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (20, 1),
   (25, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (20, 2), (8, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (20, 1),
   (25, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (20, 2), (8, 3), (25, 2), (3, 6),
   (9, 3), (3, 7), (8, 4), (3, 8), (9, 4),
   (20, 3), (25, 3), (3, 9), (8, 5), (3, 10),
   (9, 5), (20, 4), (3, 11), (8, 6), (25, 4),
   (3, 12), (9, 6), (3, 13), (8, 7), (20, 5),
   (3, 14), (9, 7), (25, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 1071 + 411 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1425, 2053, 1398, 1404, 1472, 1399, 1405, 1473, 1427, 1429, 1442, 1406,
     1474, 1443, 1407, 1436, 1477, 1431, 1437, 1446, 1452, 1478, 1447, 1438,
     1479, 1457, 1439, 1489, 1454, 1504, 1458, 1455, 1490, 1459, 1461, 1491,
     1493, 1506, 1508, 1462, 1468, 1494, 1463, 1469, 1495, 1501, 1510, 1516,
     1470, 1511, 1502, 1471, 1521, 1503, 1890, 1518, 1846, 1522, 1519, 1847,
     1523, 1525, 1885, 1894]
  , [     1900, 1854, 1526, 1532, 1855, 1527, 1533, 2188, 1902, 2165, 1906, 1534,
     1932, 1907, 1535, 1933, 2240, 1937, 2173, 1910, 1916, 1984, 1911, 1917,
     1985, 1939, 1941, 1954, 1918, 1986, 1955, 1919, 1948, 1989, 1943, 1949,
     1958, 1964, 1990, 1959, 1950, 1991, 1969, 1951, 2001, 1966, 2016, 1970,
     1967, 2002, 1971, 1973, 2003, 2005, 2018, 2020, 1974, 1980, 2006, 1975,
     1981, 2007, 2013, 2022]
  , [     2028, 1982, 2023, 2014, 1983, 2033, 2015, 2359, 2030, 2293, 2034, 2031,
     2412, 2035, 2037, 2300, 2367, 2295, 2301, 2038, 2044, 4145, 2039, 2045,
     2444, 2419, 2303, 2445, 2046, 2449, 4149, 2047, 2428, 2496, 2423, 2429,
     2497, 2451, 2453, 2466, 2430, 2498, 2467, 2431, 2460, 2501, 2455, 2461,
     2470, 2476, 2502, 2471, 2462, 2503, 2481, 2463, 2513, 2478, 2528, 2482,
     2479, 2514, 2483, 2485]
  , [     2515, 2517, 2530, 2532, 2486, 2492, 2518, 2487, 2493, 2519, 2525, 2534,
     2540, 2494, 2535, 2526, 2495, 2545, 2527, 2914, 2542, 2870, 2546, 2543,
     2871, 2547, 2549, 2909, 2918, 2924, 2878, 2550, 2556, 2879, 2551, 2557,
     4284, 2926, 4279, 2930, 2558, 2956, 2931, 2559, 2957, 4327, 2961, 4287,
     2934, 2940, 3008, 2935, 2941, 3009, 2963, 2965, 2978, 2942, 3010, 2979,
     2943, 2972, 3013, 2967]
  , [     2973, 2982, 2988, 3014, 2983, 2974, 3015, 2993, 2975, 3025, 2990, 3040,
     2994, 2991, 3026, 2995, 2997, 3027, 3029, 3042, 3044, 2998, 3004, 3030,
     2999, 3005, 3031, 3037, 3046, 3052, 3006, 3047, 3038, 3007, 3057, 3039,
     3170, 3054, 3126, 3058, 3055, 3127, 3059, 3061, 3165, 3174, 3180, 3134,
     3062, 3068, 3135, 3063, 3069, 4540, 3182, 4535, 3186, 3070, 3212, 3187,
     3071, 3213, 4583, 3217]
  , [     4543, 3190, 3196, 3264, 3191, 3197, 3265, 3219, 3221, 3234, 3198, 3266,
     3235, 3199, 3228, 3269, 3223, 3229, 3238, 3244, 3270, 3239, 3230, 3271,
     3249, 3231, 3281, 3246, 3296, 3250, 3247, 3282, 3251, 3253, 3283, 3285,
     3298, 3300, 3254, 3260, 3286, 3255, 3261, 3287, 3293, 3302, 3308, 3262,
     3303, 3294, 3263, 3313, 3295, 3426, 3310, 3382, 3314, 3311, 3383, 3315,
     3317, 3421, 3430, 3436]
  , [     3390, 3318, 3324, 3391, 3319, 3325, 5052, 3438, 5047, 3442, 3326, 3468,
     3443, 3327, 3469, 5095, 3473, 5055, 3446, 3452, 3520, 3447, 3453, 3521,
     3475, 3477, 3490, 3454, 3522, 3491, 3455, 3484, 3525, 3479, 3485, 3494,
     3500, 3526, 3495, 3486, 3527, 3505, 3487, 3537, 3502, 3552, 3506, 3503,
     3538, 3507, 3509, 3539, 3541, 3554, 3556, 3510, 3516, 3542, 3511, 3517,
     3543, 3549, 3558, 3564]
  , [     3518, 3559, 3550, 3519, 3569, 3551, 3938, 3566, 3894, 3570, 3567, 3895,
     3571, 3573, 3933, 3942, 3948, 3902, 3574, 3580, 3903, 3575, 3581, 5308,
     3950, 5303, 3954, 3582, 3980, 3955, 3583, 3981, 5351, 3985, 5311, 3958,
     3964, 4032, 3959, 3965, 4033, 3987, 3989, 4002, 3966, 4034, 4003, 3967,
     3996, 4037, 3991, 3997, 4006, 4012, 4038, 4007, 3998, 4039, 4017, 3999,
     4049, 4014, 4064, 4018]
  , [     4015, 4050, 4019, 4021, 4051, 4053, 4066, 4068, 4022, 4028, 4054, 4023,
     4029, 4055, 4061, 4070, 4076, 4030, 4071, 4062, 4031, 4081, 4063, 5534,
     4078, 5553, 4082, 4079, 5550, 4083, 4085, 5551, 5586, 5555, 5557, 4086,
     4092, 5602, 4087, 4093, 5564, 5590, 5559, 5565, 4094, 5597, 5606, 4095,
     5566, 5607, 5598, 5567, 5617, 5599, 5986, 5614, 5942, 5618, 5615, 5943,
     5619, 5621, 5981, 5990]
  , [     5996, 5950, 5622, 5628, 5951, 5623, 5629, 6284, 5998, 6261, 6002, 5630,
     6028, 6003, 5631, 6029, 6336, 6033, 6269, 6006, 6012, 6080, 6007, 6013,
     6081, 6035, 6037, 6050, 6014, 6082, 6051, 6015, 6044, 6085, 6039, 6045,
     6054, 6060, 6086, 6055, 6046, 6087, 6065, 6047, 6097, 6062, 6112, 6066,
     6063, 6098, 6067, 6069, 6099, 6101, 6114, 6116, 6070, 6076, 6102, 6071,
     6077, 6103, 6109, 6118]
  , [     6124, 6078, 6119, 6110, 6079, 6129, 6111, 6455, 6126, 6389, 6130, 6127,
     6508, 6131, 6133, 6396, 6463, 6391, 6397, 6134, 6140]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 661,
    maskSum lsU (getMask i) = i + 411 := by decide

theorem M_ok : ∀ i ∈ Finset.range 661,
    maskSum lsU (getMask i) = i + 411 := by
  intro i hi
  have hi' : i < 661 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 411 ≤ n → n ≤ 1071 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 411), ?_⟩
  have h := M_ok (n - 411) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 411 ≤ n → n + 411 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 411 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 411 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (411 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3892025
