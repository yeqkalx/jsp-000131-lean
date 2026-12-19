import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 21, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 21, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `678` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·408 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3892122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 21, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 408

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (21, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (21, 2), (22, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (21, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (3, 5), (21, 2), (22, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (8, 4), (3, 8), (9, 4),
   (21, 3), (22, 3), (3, 9), (8, 5), (3, 10),
   (9, 5), (3, 11), (21, 4), (22, 4), (8, 6),
   (3, 12), (9, 6), (3, 13), (8, 7), (21, 5),
   (3, 14), (9, 7), (22, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 1085 + 408 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1415, 1421, 1440, 1398, 1404, 1441, 1399, 1405, 1795, 1423, 1428, 1444,
     1406, 1429, 1445, 1407, 1476, 1799, 1430, 1436, 1452, 1431, 1437, 1453,
     1478, 1484, 1457, 1438, 1454, 1504, 1439, 1455, 1460, 1486, 1459, 1461,
     1487, 1492, 1508, 1491, 1462, 1468, 1868, 1463, 1469, 1494, 1500, 1516,
     1495, 1470, 1517, 1843, 1471, 1521, 1502, 1518, 1875, 1503, 1519, 1524,
     1847, 1523, 1525, 1884]
  , [     1900, 1879, 1854, 1526, 1532, 1855, 1527, 1533, 1902, 1925, 1887, 1903,
     1534, 2118, 1907, 1535, 2078, 1927, 1933, 1952, 1910, 1916, 1953, 1911,
     1917, 2127, 1935, 1940, 1956, 1918, 1941, 1957, 1919, 1988, 2134, 1942,
     1948, 1964, 1943, 1949, 1965, 1990, 1996, 1969, 1950, 1966, 2016, 1951,
     1967, 1972, 1998, 1971, 1973, 1999, 2004, 2020, 2003, 1974, 1980, 2167,
     1975, 1981, 2006, 2012]
  , [     2028, 2007, 1982, 2029, 2175, 1983, 2033, 2014, 2030, 2220, 2015, 2031,
     2036, 2246, 2035, 2037, 2206, 2222, 2272, 2207, 2038, 2044, 2254, 2039,
     2045, 2255, 2260, 2276, 2259, 2046, 2236, 2380, 2047, 2237, 2262, 2268,
     2284, 2263, 2238, 2285, 2355, 2239, 2289, 2270, 2286, 2387, 2271, 2287,
     2292, 2359, 2291, 2293, 2396, 2412, 2391, 2366, 2294, 2300, 2367, 2295,
     2301, 2414, 2437, 2399]
  , [     2415, 2302, 4275, 2419, 2303, 4308, 2439, 2445, 2464, 2422, 2428, 2465,
     2423, 2429, 2819, 2447, 2452, 2468, 2430, 2453, 2469, 2431, 2500, 2823,
     2454, 2460, 2476, 2455, 2461, 2477, 2502, 2508, 2481, 2462, 2478, 2528,
     2463, 2479, 2484, 2510, 2483, 2485, 2511, 2516, 2532, 2515, 2486, 2492,
     2892, 2487, 2493, 2518, 2524, 2540, 2519, 2494, 2541, 2867, 2495, 2545,
     2526, 2542, 2899, 2527]
  , [     2543, 2548, 2871, 2547, 2549, 2908, 2924, 2903, 2878, 2550, 2556, 2879,
     2551, 2557, 2926, 2949, 2911, 2927, 2558, 4531, 2931, 2559, 4564, 2951,
     2957, 2976, 2934, 2940, 2977, 2935, 2941, 3075, 2959, 2964, 2980, 2942,
     2965, 2981, 2943, 3012, 3079, 2966, 2972, 2988, 2967, 2973, 2989, 3014,
     3020, 2993, 2974, 2990, 3040, 2975, 2991, 2996, 3022, 2995, 2997, 3023,
     3028, 3044, 3027, 2998]
  , [     3004, 3148, 2999, 3005, 3030, 3036, 3052, 3031, 3006, 3053, 3123, 3007,
     3057, 3038, 3054, 3155, 3039, 3055, 3060, 3127, 3059, 3061, 3164, 3180,
     3159, 3134, 3062, 3068, 3135, 3063, 3069, 3182, 3205, 3167, 3183, 3070,
     5043, 3187, 3071, 5076, 3207, 3213, 3232, 3190, 3196, 3233, 3191, 3197,
     3331, 3215, 3220, 3236, 3198, 3221, 3237, 3199, 3268, 3335, 3222, 3228,
     3244, 3223, 3229, 3245]
  , [     3270, 3276, 3249, 3230, 3246, 3296, 3231, 3247, 3252, 3278, 3251, 3253,
     3279, 3284, 3300, 3283, 3254, 3260, 3404, 3255, 3261, 3286, 3292, 3308,
     3287, 3262, 3309, 3379, 3263, 3313, 3294, 3310, 3411, 3295, 3311, 3316,
     3383, 3315, 3317, 3420, 3436, 3415, 3390, 3318, 3324, 3391, 3319, 3325,
     3438, 3461, 3423, 3439, 3326, 5299, 3443, 3327, 5332, 3463, 3469, 3488,
     3446, 3452, 3489, 3447]
  , [     3453, 3843, 3471, 3476, 3492, 3454, 3477, 3493, 3455, 3524, 3847, 3478,
     3484, 3500, 3479, 3485, 3501, 3526, 3532, 3505, 3486, 3502, 3552, 3487,
     3503, 3508, 3534, 3507, 3509, 3535, 3540, 3556, 3539, 3510, 3516, 3916,
     3511, 3517, 3542, 3548, 3564, 3543, 3518, 3565, 3891, 3519, 3569, 3550,
     3566, 3923, 3551, 3567, 3572, 3895, 3571, 3573, 3932, 3948, 3927, 3902,
     3574, 3580, 3903, 3575]
  , [     3581, 3950, 3973, 3935, 3951, 3582, 5555, 3955, 3583, 5588, 3975, 3981,
     4000, 3958, 3964, 4001, 3959, 3965, 5596, 3983, 3988, 4004, 3966, 3989,
     4005, 3967, 4036, 5614, 3990, 3996, 4012, 3991, 3997, 4013, 4038, 4044,
     4017, 3998, 4014, 4064, 3999, 4015, 4020, 4046, 4019, 4021, 4047, 4052,
     4068, 4051, 4022, 4028, 6174, 4023, 4029, 4054, 4060, 4076, 4055, 4030,
     4077, 6223, 4031, 4081]
  , [     4062, 4078, 6037, 4063, 4079, 4084, 6230, 4083, 4085, 6060, 6039, 6045,
     6061, 4086, 4092, 6065, 4087, 4093, 6112, 6047, 6063, 6068, 4094, 6067,
     6069, 4095, 6100, 6116, 6099, 6070, 6076, 6263, 6071, 6077, 6102, 6108,
     6124, 6103, 6078, 6125, 6271, 6079, 6129, 6110, 6126, 6316, 6111, 6127,
     6132, 6342, 6131, 6133, 6302, 6318, 6368, 6303, 6134, 6140, 6350, 6135,
     6141, 6351, 6356, 6372]
  , [     6355, 6142, 6332, 6476, 6143, 6333, 6358, 6364, 6380, 6359, 6334, 6381,
     6451, 6335, 6385, 6366, 6382, 6483, 6367, 6383, 6388, 6455, 6387, 6389,
     6492, 6508, 6487, 6462, 6390, 6396, 6463, 6391, 6397, 6510, 6533, 6495,
     6511, 6398]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 678,
    maskSum lsU (getMask i) = i + 408 := by decide

theorem M_ok : ∀ i ∈ Finset.range 678,
    maskSum lsU (getMask i) = i + 408 := by
  intro i hi
  have hi' : i < 678 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 408 ≤ n → n ≤ 1085 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 408), ?_⟩
  have h := M_ok (n - 408) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 408 ≤ n → n + 408 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 408 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 408 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (408 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3892122
