import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `508` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·84 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458918

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 84

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (18, 2), (8, 3), (5, 4),
   (9, 3), (4, 5), (5, 5), (4, 6), (8, 4),
   (18, 3), (9, 4), (5, 6), (4, 7), (8, 5),
   (9, 5), (4, 8), (5, 7), (18, 4), (4, 9),
   (8, 6), (5, 8), (9, 6), (4, 10), (18, 5),
   (5, 9), (8, 7), (4, 11), (9, 7), (5, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 591 + 84 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     145, 127, 142, 162, 148, 147, 143, 163, 149, 150, 154, 166,
     170, 151, 155, 167, 171, 157, 158, 173, 174, 208, 159, 179,
     175, 209, 181, 182, 186, 212, 211, 183, 187, 213, 214, 189,
     190, 234, 215, 219, 191, 235, 221, 222, 237, 238, 596, 223,
     243, 239, 597, 245, 246, 250, 618, 599, 247, 251, 394, 605,
     253, 254, 395, 1038]
  , [     401, 255, 398, 418, 404, 403, 399, 419, 405, 406, 410, 422,
     426, 407, 411, 423, 427, 413, 414, 429, 430, 464, 415, 435,
     431, 465, 437, 438, 442, 468, 467, 439, 443, 469, 470, 445,
     446, 490, 471, 475, 447, 491, 477, 478, 493, 494, 724, 479,
     499, 495, 725, 501, 502, 506, 746, 727, 503, 507, 747, 733,
     509, 510, 750, 1166]
  , [     735, 511, 751, 1167, 757, 758, 762, 1178, 1190, 759, 763, 906,
     1191, 765, 766, 907, 1197, 913, 767, 910, 930, 916, 915, 911,
     931, 917, 918, 922, 934, 938, 919, 923, 935, 939, 925, 926,
     941, 942, 976, 927, 947, 943, 977, 949, 950, 954, 980, 979,
     951, 955, 981, 982, 957, 958, 1002, 983, 987, 959, 1003, 989,
     990, 1005, 1006, 1422]
  , [     991, 1011, 1007, 1423, 1013, 1014, 1018, 1434, 1446, 1015, 1019, 1435,
     1447, 1021, 1022, 1438, 1453, 1454, 1023, 1439, 1459, 1455, 1489, 1461,
     1462, 1466, 1492, 1491, 1463, 1467, 1493, 1494, 1469, 1470, 1514, 1495,
     1499, 1471, 1515, 1501, 1502, 1517, 1518, 1748, 1503, 1523, 1519, 1749,
     1525, 1526, 1530, 1770, 1751, 1527, 1531, 1771, 1757, 1533, 1534, 1774,
     2173, 1759, 1535, 1775]
  , [     2193, 1781, 1782, 1786, 2196, 2195, 1783, 1787, 1930, 2198, 1789, 1790,
     1931, 2199, 1937, 1791, 1934, 1954, 1940, 1939, 1935, 1955, 1941, 1942,
     1946, 1958, 1962, 1943, 1947, 1959, 1963, 1949, 1950, 1965, 1966, 2000,
     1951, 1971, 1967, 2001, 1973, 1974, 1978, 2004, 2003, 1975, 1979, 2005,
     2006, 1981, 1982, 2026, 2007, 2011, 1983, 2027, 2013, 2014, 2029, 2030,
     2301, 2015, 2035, 2031]
  , [     2449, 2037, 2038, 2042, 2452, 2451, 2039, 2043, 2453, 2454, 2045, 2046,
     2474, 2455, 2459, 2047, 2475, 2461, 2462, 2477, 2478, 2512, 2463, 2483,
     2479, 2513, 2485, 2486, 2490, 2516, 2515, 2487, 2491, 2517, 2518, 2493,
     2494, 2538, 2519, 2523, 2495, 2539, 2525, 2526, 2541, 2542, 2772, 2527,
     2547, 2543, 2773, 2549, 2550, 2554, 2794, 2775, 2551, 2555, 2795, 2781,
     2557, 2558, 2798, 3214]
  , [     2783, 2559, 2799, 3215, 2805, 2806, 2810, 3226, 3238, 2807, 2811, 2954,
     3239, 2813, 2814, 2955, 3245, 2961, 2815, 2958, 2978, 2964, 2963, 2959,
     2979, 2965, 2966, 2970, 2982, 2986, 2967, 2971, 2983, 2987, 2973, 2974,
     2989, 2990, 3024, 2975, 2995, 2991, 3025, 2997, 2998, 3002, 3028, 3027,
     2999, 3003, 3029, 3030, 3005, 3006, 3050, 3031, 3035, 3007, 3051, 3037,
     3038, 3053, 3054, 3470]
  , [     3039, 3059, 3055, 3471, 3061, 3062, 3066, 3482, 3494, 3063, 3067, 3483,
     3495, 3069, 3070, 3486, 3501, 3502, 3071, 3487, 3507, 3503, 3537, 3509,
     3510, 3514, 3540, 3539, 3511, 3515, 3541, 3542, 3517, 3518, 3562, 3543,
     3547, 3519, 3563, 3549, 3550, 3565, 3566, 3796, 3551, 3571, 3567, 3797,
     3573, 3574, 3578, 3818, 3799, 3575, 3579, 3819, 3805, 3581, 3582, 3822]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 508,
    maskSum lsU (getMask i) = i + 84 := by decide

theorem M_ok : ∀ i ∈ Finset.range 508,
    maskSum lsU (getMask i) = i + 84 := by
  intro i hi
  have hi' : i < 508 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 84 ≤ n → n ≤ 591 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 84), ?_⟩
  have h := M_ok (n - 84) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 84 ≤ n → n + 84 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 84 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 84 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (84 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458918
