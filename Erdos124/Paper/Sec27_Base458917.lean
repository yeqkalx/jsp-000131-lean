import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `431` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·122 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458917

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 122

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (17, 2), (8, 3), (5, 4),
   (9, 3), (4, 5), (5, 5), (4, 6), (8, 4),
   (17, 3), (9, 4), (5, 6), (4, 7), (8, 5),
   (9, 5), (4, 8), (5, 7), (17, 4), (4, 9),
   (8, 6), (5, 8), (9, 6), (4, 10), (17, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 552 + 122 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     215, 191, 235, 1024, 221, 222, 238, 1025, 244, 223, 239, 386,
     245, 246, 250, 387, 1030, 247, 251, 390, 394, 253, 254, 391,
     395, 628, 255, 397, 398, 629, 404, 403, 399, 1050, 405, 406,
     410, 426, 637, 407, 411, 427, 1070, 413, 414, 430, 1071, 436,
     415, 431, 1082, 437, 438, 442, 682, 468, 439, 443, 683, 469,
     445, 446, 490, 1131]
  , [     471, 447, 491, 1134, 477, 478, 494, 1135, 500, 479, 495, 1146,
     501, 502, 506, 746, 1158, 503, 507, 747, 1159, 509, 510, 750,
     1165, 756, 511, 751, 898, 757, 758, 762, 899, 1178, 759, 763,
     902, 906, 765, 766, 903, 907, 1198, 767, 909, 910, 1199, 916,
     915, 911, 1210, 917, 918, 922, 938, 1579, 919, 923, 939, 1258,
     925, 926, 942, 1259]
  , [     948, 927, 943, 1262, 949, 950, 954, 1263, 980, 951, 955, 1274,
     981, 957, 958, 1002, 1414, 983, 959, 1003, 1415, 989, 990, 1006,
     1421, 1012, 991, 1007, 1427, 1013, 1014, 1018, 1430, 1434, 1015, 1019,
     1431, 1435, 1021, 1022, 1437, 1438, 1454, 1023, 1460, 1439, 1455, 2100,
     1461, 1462, 1466, 1706, 1492, 1463, 1467, 1707, 1493, 1469, 1470, 1514,
     2109, 1495, 1471, 1515]
  , [     2135, 1501, 1502, 1518, 2141, 1524, 1503, 1519, 2164, 1525, 1526, 1530,
     1770, 2166, 1527, 1531, 1771, 2167, 1533, 1534, 1774, 2173, 1780, 1535,
     1775, 1922, 1781, 1782, 1786, 1923, 2196, 1783, 1787, 1926, 1930, 1789,
     1790, 1927, 1931, 2199, 1791, 1933, 1934, 2205, 1940, 1939, 1935, 2228,
     1941, 1942, 1946, 1962, 2230, 1943, 1947, 1963, 2231, 1949, 1950, 1966,
     2237, 1972, 1951, 1967]
  , [     2263, 1973, 1974, 1978, 2269, 2004, 1975, 1979, 2292, 2005, 1981, 1982,
     2026, 2294, 2007, 1983, 2027, 2295, 2013, 2014, 2030, 2301, 2036, 2015,
     2031, 2676, 2037, 2038, 2042, 2677, 2452, 2039, 2043, 3098, 2453, 2045,
     2046, 2474, 2685, 2455, 2047, 2475, 3118, 2461, 2462, 2478, 3119, 2484,
     2463, 2479, 3130, 2485, 2486, 2490, 2730, 2516, 2487, 2491, 2731, 2517,
     2493, 2494, 2538, 3179]
  , [     2519, 2495, 2539, 3182, 2525, 2526, 2542, 3183, 2548, 2527, 2543, 3194,
     2549, 2550, 2554, 2794, 3206, 2551, 2555, 2795, 3207, 2557, 2558, 2798,
     3213, 2804, 2559, 2799, 2946, 2805, 2806, 2810, 2947, 3226, 2807, 2811,
     2950, 2954, 2813, 2814, 2951, 2955, 3246, 2815, 2957, 2958, 3247, 2964,
     2963, 2959, 3258, 2965, 2966, 2970, 2986, 3627, 2967, 2971, 2987, 3306,
     2973, 2974, 2990, 3307]
  , [     2996, 2975, 2991, 3310, 2997, 2998, 3002, 3311, 3028, 2999, 3003, 3322,
     3029, 3005, 3006, 3050, 3462, 3031, 3007, 3051, 3463, 3037, 3038, 3054,
     3469, 3060, 3039, 3055, 3475, 3061, 3062, 3066, 3478, 3482, 3063, 3067,
     3479, 3483, 3069, 3070, 3485, 3486, 3502, 3071, 3508, 3487, 3503]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 431,
    maskSum lsU (getMask i) = i + 122 := by decide

theorem M_ok : ∀ i ∈ Finset.range 431,
    maskSum lsU (getMask i) = i + 122 := by
  intro i hi
  have hi' : i < 431 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 122 ≤ n → n ≤ 552 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 122), ?_⟩
  have h := M_ok (n - 122) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 122 ≤ n → n + 122 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 122 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 122 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (122 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458917
