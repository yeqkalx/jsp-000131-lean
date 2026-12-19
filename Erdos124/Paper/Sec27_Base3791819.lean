import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `426` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·394 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 394

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (18, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (18, 2), (7, 3), (19, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (18, 3), (3, 8),
   (9, 4), (19, 3), (7, 5), (3, 9), (3, 10),
   (9, 5), (18, 4), (7, 6), (19, 4), (3, 11),
   (3, 12), (9, 6), (7, 7), (3, 13), (18, 5),
   (19, 5), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 819 + 394 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1374, 1390, 4150, 1375, 1391, 1442, 1397, 1423, 1443, 1429, 1398, 1792,
     1404, 1399, 1446, 1405, 1431, 1447, 1437, 1406, 1796, 1795, 1407, 1454,
     1484, 1439, 1455, 1485, 1461, 1804, 1799, 1486, 1462, 1492, 1468, 1463,
     1493, 1469, 1812, 1807, 1494, 1470, 1500, 1495, 1471, 1501, 1517, 1820,
     1815, 1502, 1518, 1837, 1503, 1519, 1822, 1525, 1868, 1823, 1839, 1526,
     1845, 1532, 1527, 1870]
  , [     1533, 1876, 1852, 1847, 1534, 1853, 1923, 1535, 1878, 1854, 1884, 1879,
     1855, 1885, 1901, 1927, 4348, 1886, 1902, 4349, 1887, 1903, 1954, 1909,
     1935, 1955, 1941, 1910, 2816, 1916, 1911, 1958, 1917, 1943, 1959, 1949,
     1918, 2820, 2819, 1919, 1966, 1996, 1951, 1967, 1997, 1973, 2828, 2823,
     1998, 1974, 2004, 1980, 1975, 2005, 1981, 2836, 2831, 2006, 1982, 2012,
     2007, 1983, 2013, 2029]
  , [     2844, 2839, 2014, 2030, 2861, 2015, 2031, 2846, 2037, 2892, 2847, 2863,
     2038, 2869, 2044, 2039, 2894, 2045, 2900, 2876, 2871, 2046, 2877, 2947,
     2047, 2902, 2878, 2908, 2903, 2879, 2909, 2925, 2951, 4604, 2910, 2926,
     4605, 2911, 2927, 2978, 2933, 2959, 2979, 2965, 2934, 3072, 2940, 2935,
     2982, 2941, 2967, 2983, 2973, 2942, 3076, 3075, 2943, 2990, 3020, 2975,
     2991, 3021, 2997, 3084]
  , [     3079, 3022, 2998, 3028, 3004, 2999, 3029, 3005, 3092, 3087, 3030, 3006,
     3036, 3031, 3007, 3037, 3053, 3100, 3095, 3038, 3054, 3117, 3039, 3055,
     3102, 3061, 3148, 3103, 3119, 3062, 3125, 3068, 3063, 3150, 3069, 3156,
     3132, 3127, 3070, 3133, 3203, 3071, 3158, 3134, 3164, 3159, 3135, 3165,
     3181, 3207, 5116, 3166, 3182, 5117, 3167, 3183, 3234, 3189, 3215, 3235,
     3221, 3190, 3328, 3196]
  , [     3191, 3238, 3197, 3223, 3239, 3229, 3198, 3332, 3331, 3199, 3246, 3276,
     3231, 3247, 3277, 3253, 3340, 3335, 3278, 3254, 3284, 3260, 3255, 3285,
     3261, 3348, 3343, 3286, 3262, 3292, 3287, 3263, 3293, 3309, 3356, 3351,
     3294, 3310, 3373, 3295, 3311, 3358, 3317, 3404, 3359, 3375, 3318, 3381,
     3324, 3319, 3406, 3325, 3412, 3388, 3383, 3326, 3389, 3459, 3327, 3414,
     3390, 3420, 3415, 3391]
  , [     3421, 3437, 3463, 5372, 3422, 3438, 5373, 3423, 3439, 3490, 3445, 3471,
     3491, 3477, 3446, 3840, 3452, 3447, 3494, 3453, 3479, 3495, 3485, 3454,
     3844, 3843, 3455, 3502, 3532, 3487, 3503, 3533, 3509, 3852, 3847, 3534,
     3510, 3540, 3516, 3511, 3541, 3517, 3860, 3855, 3542, 3518, 3548, 3543,
     3519, 3549, 3565, 3868, 3863, 3550, 3566, 3885, 3551, 3567, 3870, 3573,
     3916, 3871, 3887, 3574]
  , [     3893, 3580, 3575, 3918, 3581, 3924, 3900, 3895, 3582, 3901, 3971, 3583,
     3926, 3902, 3932, 3927, 3903, 3933, 3949, 3975, 5628, 3934, 3950, 5629,
     3935, 3951, 4002, 3957, 3983, 4003, 3989, 3958, 5950, 3964, 3959, 4006,
     3965, 3991, 4007, 3997, 3966, 5998]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 426,
    maskSum lsU (getMask i) = i + 394 := by decide

theorem M_ok : ∀ i ∈ Finset.range 426,
    maskSum lsU (getMask i) = i + 394 := by
  intro i hi
  have hi' : i < 426 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 394 ≤ n → n ≤ 819 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 394), ?_⟩
  have h := M_ok (n - 394) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 394 ≤ n → n + 394 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 394 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 394 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (394 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791819
