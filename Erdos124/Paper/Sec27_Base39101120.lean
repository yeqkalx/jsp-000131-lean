import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 11, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 11, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `482` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·117 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101120

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 11, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 117

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2), (3, 5), (20, 2), (3, 6), (9, 3),
   (10, 3), (11, 3), (3, 7), (3, 8), (9, 4),
   (20, 3), (10, 4), (11, 4), (3, 9), (3, 10),
   (9, 5), (10, 5), (20, 4), (11, 5), (3, 11),
   (3, 12), (9, 6), (10, 6), (3, 13), (11, 6),
   (20, 5), (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 598 + 117 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     194, 200, 166, 158, 178, 167, 159, 179, 185, 198, 202, 210,
     174, 182, 186, 175, 183, 187, 1041, 206, 214, 218, 207, 190,
     219, 241, 191, 569, 582, 230, 222, 242, 231, 223, 243, 249,
     571, 1051, 590, 238, 246, 250, 239, 247, 251, 384, 1055, 1075,
     385, 606, 254, 615, 607, 255, 386, 392, 400, 387, 393, 401,
     634, 623, 631, 390]
  , [     394, 402, 391, 395, 403, 409, 1118, 1138, 448, 398, 406, 410,
     399, 407, 411, 433, 1142, 450, 456, 422, 414, 434, 423, 415,
     435, 441, 454, 458, 466, 430, 438, 442, 431, 439, 443, 1169,
     462, 470, 474, 463, 446, 475, 497, 447, 697, 710, 486, 478,
     498, 487, 479, 499, 505, 699, 1179, 718, 494, 502, 506, 495,
     503, 507, 703, 1183]
  , [     1203, 742, 734, 510, 743, 735, 511, 761, 1199, 1207, 1211, 750,
     758, 762, 751, 759, 763, 896, 1265, 1215, 897, 1606, 766, 1246,
     1266, 767, 898, 904, 912, 899, 905, 913, 1262, 1270, 1274, 902,
     906, 914, 903, 907, 915, 921, 1630, 1278, 960, 910, 918, 922,
     911, 919, 923, 945, 1425, 962, 968, 934, 926, 946, 935, 927,
     947, 953, 966, 970]
  , [     978, 942, 950, 954, 943, 951, 955, 1435, 974, 982, 986, 975,
     958, 987, 1009, 959, 1439, 1459, 998, 990, 1010, 999, 991, 1011,
     1017, 1455, 1463, 1467, 1006, 1014, 1018, 1007, 1015, 1019, 1499, 1521,
     1471, 1721, 1734, 1022, 1502, 1522, 1023, 1503, 1523, 1529, 1723, 2199,
     1742, 1518, 1526, 1530, 1519, 1527, 1531, 1727, 2215, 2207, 1766, 1758,
     1534, 1767, 1759, 1535]
  , [     1785, 2234, 2223, 2231, 1774, 1782, 1786, 1775, 1783, 1787, 1920, 2267,
     2289, 1921, 2617, 1790, 2278, 2270, 1791, 1922, 1928, 1936, 1923, 1929,
     1937, 2638, 2286, 2294, 1926, 1930, 1938, 1927, 1931, 1939, 1945, 2433,
     2654, 1984, 1934, 1942, 1946, 1935, 1943, 1947, 1969, 2441, 1986, 1992,
     1958, 1950, 1970, 1959, 1951, 1971, 1977, 1990, 1994, 2002, 1966, 1974,
     1978, 1967, 1975, 1979]
  , [     2455, 1998, 2006, 2010, 1999, 1982, 2011, 2033, 1983, 2471, 2463, 2022,
     2014, 2034, 2023, 2015, 2035, 2041, 2490, 2479, 2487, 2030, 2038, 2042,
     2031, 2039, 2043, 2494, 2523, 2545, 2495, 2745, 2046, 2534, 2526, 2047,
     2535, 2527, 2547, 2553, 2747, 3227, 2766, 2542, 2550, 2554, 2543, 2551,
     2555, 2751, 3231, 3251, 2790, 2782, 2558, 2791, 2783, 2559, 2809, 3247,
     3255, 3259, 2798, 2806]
  , [     2810, 2799, 2807, 2811, 2944, 3313, 3263, 2945, 3654, 2814, 3294, 3314,
     2815, 2946, 2952, 2960, 2947, 2953, 2961, 3310, 3318, 3322, 2950, 2954,
     2962, 2951, 2955, 2963, 2969, 3678, 3326, 3008, 2958, 2966, 2970, 2959,
     2967, 2971, 2993, 3473, 3010, 3016, 2982, 2974, 2994, 2983, 2975, 2995,
     3001, 3014, 3018, 3026, 2990, 2998, 3002, 2991, 2999, 3003, 3483, 3022,
     3030, 3034, 3023, 3006]
  , [     3035, 3057, 3007, 3487, 3507, 3046, 3038, 3058, 3047, 3039, 3059, 3065,
     3503, 3511, 3515, 3054, 3062, 3066, 3055, 3063, 3067, 3547, 3569, 3519,
     3769, 3782, 3070, 3550, 3570, 3071, 3551, 3571, 3577, 3771]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 482,
    maskSum lsU (getMask i) = i + 117 := by decide

theorem M_ok : ∀ i ∈ Finset.range 482,
    maskSum lsU (getMask i) = i + 117 := by
  intro i hi
  have hi' : i < 482 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 117 ≤ n → n ≤ 598 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 117), ?_⟩
  have h := M_ok (n - 117) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 117 ≤ n → n + 117 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 117 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 117 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (117 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101120
