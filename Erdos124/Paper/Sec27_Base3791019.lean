import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `473` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791019

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (7, 3), (19, 2), (3, 6),
   (9, 3), (10, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (19, 3), (10, 4), (7, 5), (3, 9),
   (3, 10), (9, 5), (10, 5), (7, 6), (19, 4),
   (3, 11), (3, 12), (9, 6), (7, 7), (10, 6),
   (3, 13), (19, 5), (3, 14), (9, 7), (7, 8),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 555 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     194, 127, 178, 172, 159, 179, 173, 181, 259, 198, 174, 182,
     199, 175, 183, 213, 189, 263, 206, 214, 190, 207, 215, 191,
     221, 241, 271, 279, 222, 242, 236, 223, 243, 237, 245, 300,
     287, 238, 246, 309, 239, 247, 302, 253, 327, 303, 311, 254,
     317, 1073, 255, 342, 318, 335, 343, 319, 349, 369, 1077, 389,
     350, 370, 364, 351]
  , [     371, 365, 373, 403, 397, 366, 374, 1086, 367, 375, 448, 381,
     407, 449, 413, 382, 1138, 450, 383, 434, 428, 415, 435, 429,
     437, 771, 454, 430, 438, 455, 431, 439, 469, 445, 775, 462,
     470, 446, 463, 471, 447, 477, 497, 783, 791, 478, 498, 492,
     479, 499, 493, 501, 812, 799, 494, 502, 821, 495, 503, 814,
     509, 839, 815, 823]
  , [     510, 829, 1260, 511, 854, 830, 847, 855, 831, 861, 881, 1333,
     901, 862, 882, 876, 863, 883, 877, 885, 915, 909, 878, 886,
     1342, 879, 887, 960, 893, 919, 961, 925, 894, 1394, 962, 895,
     946, 940, 927, 947, 941, 949, 1398, 966, 942, 950, 967, 943,
     951, 981, 957, 1406, 974, 982, 958, 975, 983, 959, 989, 1009,
     1461, 1795, 990, 1010]
  , [     1004, 991, 1011, 1005, 1013, 1469, 1799, 1006, 1014, 1470, 1007, 1015,
     1471, 1021, 1521, 1807, 1815, 1022, 1522, 1516, 1023, 1523, 1517, 1525,
     1836, 1823, 1518, 1526, 1845, 1519, 1527, 1838, 1533, 1863, 1839, 1847,
     1534, 1853, 2189, 1535, 1878, 1854, 1871, 1879, 1855, 1885, 1905, 2241,
     1925, 1886, 1906, 1900, 1887, 1907, 1901, 1909, 1939, 1933, 1902, 1910,
     2246, 1903, 1911, 1984]
  , [     1917, 1943, 1985, 1949, 1918, 2254, 1986, 1919, 1970, 1964, 1951, 1971,
     1965, 1973, 2327, 1990, 1966, 1974, 1991, 1967, 1975, 2005, 1981, 2335,
     1998, 2006, 1982, 1999, 2007, 1983, 2013, 2033, 2351, 2359, 2014, 2034,
     2028, 2015, 2035, 2029, 2037, 2391, 2367, 2030, 2038, 3125, 2031, 2039,
     2418, 2045, 2399, 2419, 2413, 2046, 2451, 2445, 2047, 2422, 3134, 2415,
     2423, 2496, 2429, 2455]
  , [     2497, 2461, 2430, 3186, 2498, 2431, 2482, 2476, 2463, 2483, 2477, 2485,
     2819, 2502, 2478, 2486, 2503, 2479, 2487, 2517, 2493, 2823, 2510, 2518,
     2494, 2511, 2519, 2495, 2525, 2545, 2831, 2839, 2526, 2546, 2540, 2527,
     2547, 2541, 2549, 2860, 2847, 2542, 2550, 2869, 2543, 2551, 2862, 2557,
     2887, 2863, 2871, 2558, 2877, 3308, 2559, 2902, 2878, 2895, 2903, 2879,
     2909, 2929, 3381, 2949]
  , [     2910, 2930, 2924, 2911, 2931, 2925, 2933, 2963, 2957, 2926, 2934, 3390,
     2927, 2935, 3008, 2941, 2967, 3009, 2973, 2942, 3442, 3010, 2943, 2994,
     2988, 2975, 2995, 2989, 2997, 3446, 3014, 2990, 2998, 3015, 2991, 2999,
     3029, 3005, 3454, 3022, 3030, 3006, 3023, 3031, 3007, 3037, 3057, 3509,
     3843, 3038, 3058, 3052, 3039, 3059, 3053, 3061, 3517, 3847, 3054, 3062,
     3518, 3055, 3063, 3519]
  , [     3069, 3569, 3855, 3863, 3070, 3570, 3564, 3071, 3571, 3565, 3573, 3884,
     3871, 3566, 3574, 3893, 3567, 3575, 3886, 3581, 3911, 3887, 3895, 3582,
     3901]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 473,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 473,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 473 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 555 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791019
