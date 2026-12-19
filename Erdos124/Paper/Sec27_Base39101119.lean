import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 11, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 11, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `463` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·126 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101119

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 11, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 126

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2), (3, 5), (19, 2), (3, 6), (9, 3),
   (10, 3), (11, 3), (3, 7), (3, 8), (9, 4),
   (19, 3), (10, 4), (11, 4), (3, 9), (3, 10),
   (9, 5), (10, 5), (19, 4), (11, 5), (3, 11),
   (3, 12), (9, 6), (10, 6), (3, 13), (11, 6),
   (19, 5), (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 588 + 126 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     198, 202, 174, 182, 186, 175, 183, 187, 1033, 1041, 206, 214,
     218, 190, 215, 219, 191, 569, 1043, 230, 234, 222, 231, 235,
     223, 249, 571, 1047, 1051, 238, 246, 250, 239, 247, 251, 575,
     384, 1055, 614, 385, 254, 615, 619, 255, 633, 386, 392, 400,
     387, 393, 401, 623, 631, 635, 390, 394, 402, 391, 395, 403,
     409, 1118, 639, 448]
  , [     398, 406, 410, 399, 407, 411, 1142, 1146, 450, 422, 426, 414,
     423, 427, 415, 441, 1150, 454, 458, 430, 438, 442, 431, 439,
     443, 1161, 1169, 462, 470, 474, 446, 471, 475, 447, 697, 1171,
     486, 490, 478, 487, 491, 479, 505, 699, 1175, 1179, 494, 502,
     506, 495, 503, 507, 703, 1195, 1183, 742, 746, 510, 743, 747,
     511, 761, 1199, 1207]
  , [     1211, 750, 758, 762, 751, 759, 763, 1239, 896, 1215, 1593, 897,
     766, 1258, 1246, 767, 1259, 898, 904, 912, 899, 905, 913, 1270,
     1274, 1263, 902, 906, 914, 903, 907, 915, 921, 1278, 1639, 960,
     910, 918, 922, 911, 919, 923, 1417, 1425, 962, 934, 938, 926,
     935, 939, 927, 953, 1427, 966, 970, 942, 950, 954, 943, 951,
     955, 1431, 1435, 974]
  , [     982, 986, 958, 983, 987, 959, 1451, 1439, 998, 1002, 990, 999,
     1003, 991, 1017, 1455, 1463, 1467, 1006, 1014, 1018, 1007, 1015, 1019,
     1495, 1499, 1471, 1721, 2187, 1022, 1514, 1502, 1023, 1515, 1503, 1529,
     1723, 2191, 2199, 1518, 1526, 1530, 1519, 1527, 1531, 1727, 2215, 2219,
     1766, 1770, 1534, 1767, 1771, 1535, 1785, 2234, 2223, 2231, 1774, 1782,
     1786, 1775, 1783, 1787]
  , [     2238, 1920, 2267, 2239, 1921, 1790, 2278, 2282, 1791, 2279, 1922, 1928,
     1936, 1923, 1929, 1937, 2286, 2294, 2298, 1926, 1930, 1938, 1927, 1931,
     1939, 1945, 2433, 2302, 1984, 1934, 1942, 1946, 1935, 1943, 1947, 2435,
     2441, 1986, 1958, 1962, 1950, 1959, 1963, 1951, 1977, 2443, 1990, 1994,
     1966, 1974, 1978, 1967, 1975, 1979, 2447, 2455, 1998, 2006, 2010, 1982,
     2007, 2011, 1983, 2471]
  , [     2475, 2022, 2026, 2014, 2023, 2027, 2015, 2041, 2490, 2479, 2487, 2030,
     2038, 2042, 2031, 2039, 2043, 2494, 2519, 2523, 2495, 2745, 2046, 2534,
     2538, 2047, 2535, 2539, 2527, 2553, 2747, 3223, 3227, 2542, 2550, 2554,
     2543, 2551, 2555, 2751, 3243, 3231, 2790, 2794, 2558, 2791, 2795, 2559,
     2809, 3247, 3255, 3259, 2798, 2806, 2810, 2799, 2807, 2811, 3287, 2944,
     3263, 3641, 2945, 2814]
  , [     3306, 3294, 2815, 3307, 2946, 2952, 2960, 2947, 2953, 2961, 3318, 3322,
     3311, 2950, 2954, 2962, 2951, 2955, 2963, 2969, 3326, 3687, 3008, 2958,
     2966, 2970, 2959, 2967, 2971, 3465, 3473, 3010, 2982, 2986, 2974, 2983,
     2987, 2975, 3001, 3475, 3014, 3018, 2990, 2998, 3002, 2991, 2999, 3003,
     3479, 3483, 3022, 3030, 3034, 3006, 3031, 3035, 3007, 3499, 3487, 3046,
     3050, 3038, 3047, 3051]
  , [     3039, 3065, 3503, 3511, 3515, 3054, 3062, 3066, 3055, 3063, 3067, 3543,
     3547, 3519, 3769]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 463,
    maskSum lsU (getMask i) = i + 126 := by decide

theorem M_ok : ∀ i ∈ Finset.range 463,
    maskSum lsU (getMask i) = i + 126 := by
  intro i hi
  have hi' : i < 463 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 126 ≤ n → n ≤ 588 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 126), ?_⟩
  have h := M_ok (n - 126) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 126 ≤ n → n + 126 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 126 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 126 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (126 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101119
