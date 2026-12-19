import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 11, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 11, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `501` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·108 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581117

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 11, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 108

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (11, 2),
   (5, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (11, 2),
   (5, 3), (4, 4), (17, 2), (8, 3), (5, 4),
   (4, 5), (11, 3), (5, 5), (4, 6), (8, 4),
   (17, 3), (11, 4), (5, 6), (4, 7), (8, 5),
   (4, 8), (5, 7), (17, 4), (11, 5), (4, 9),
   (8, 6), (5, 8), (4, 10), (17, 5), (11, 6),
   (5, 9), (8, 7), (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 608 + 108 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     159, 175, 182, 226, 185, 186, 183, 227, 188, 187, 214, 230,
     189, 190, 215, 231, 220, 191, 235, 242, 221, 222, 238, 243,
     385, 223, 239, 246, 388, 249, 250, 247, 389, 252, 251, 393,
     394, 253, 254, 396, 395, 402, 255, 397, 398, 403, 419, 408,
     399, 406, 422, 409, 410, 407, 423, 412, 411, 427, 434, 413,
     414, 430, 435, 567]
  , [     415, 431, 438, 482, 441, 442, 439, 483, 444, 443, 470, 486,
     445, 446, 471, 487, 476, 447, 491, 498, 477, 478, 494, 499,
     631, 479, 495, 502, 649, 505, 506, 503, 652, 508, 507, 639,
     653, 509, 510, 675, 664, 655, 511, 678, 665, 666, 663, 679,
     668, 667, 683, 690, 669, 670, 686, 691, 1181, 671, 687, 694,
     738, 697, 698, 695]
  , [     739, 700, 699, 726, 742, 701, 702, 727, 743, 732, 703, 747,
     754, 733, 734, 750, 755, 897, 735, 751, 758, 900, 761, 762,
     759, 901, 764, 763, 905, 906, 765, 766, 908, 907, 914, 767,
     909, 910, 915, 931, 920, 911, 918, 934, 921, 922, 919, 935,
     924, 923, 939, 946, 925, 926, 942, 947, 1437, 927, 943, 950,
     994, 953, 954, 951]
  , [     995, 956, 955, 982, 998, 957, 958, 983, 999, 988, 959, 1003,
     1010, 989, 990, 1006, 1011, 1501, 991, 1007, 1014, 1655, 1017, 1018,
     1015, 1673, 1020, 1019, 1527, 1676, 1021, 1022, 1663, 1677, 1533, 1023,
     1699, 1688, 1679, 1535, 1702, 1689, 1690, 1687, 1703, 1692, 1691, 1707,
     1714, 1693, 1694, 1710, 1715, 2199, 1695, 1711, 1718, 1762, 1721, 1722,
     1719, 1763, 1724, 1723]
  , [     1750, 1766, 1725, 1726, 1751, 1767, 1756, 1727, 1771, 1778, 1757, 1758,
     1774, 1779, 1921, 1759, 1775, 1782, 1924, 1785, 1786, 1783, 1925, 1788,
     1787, 1929, 1930, 1789, 1790, 1932, 1931, 1938, 1791, 1933, 1934, 1939,
     1955, 1944, 1935, 1942, 1958, 1945, 1946, 1943, 1959, 1948, 1947, 1963,
     1970, 1949, 1950, 1966, 1971, 2455, 1951, 1967, 1974, 2018, 1977, 1978,
     1975, 2019, 1980, 1979]
  , [     2006, 2022, 1981, 1982, 2007, 2023, 2012, 1983, 2027, 2034, 2013, 2014,
     2030, 2035, 2519, 2015, 2031, 2038, 2539, 2041, 2042, 2039, 2542, 2044,
     2043, 2527, 2543, 2045, 2046, 2553, 2554, 2551, 2047, 2556, 2555, 2687,
     2701, 2557, 2558, 2723, 2712, 2703, 2559, 2726, 2713, 2714, 2711, 2727,
     2716, 2715, 2731, 2738, 2717, 2718, 2734, 2739, 3229, 2719, 2735, 2742,
     2786, 2745, 2746, 2743]
  , [     2787, 2748, 2747, 2774, 2790, 2749, 2750, 2775, 2791, 2780, 2751, 2795,
     2802, 2781, 2782, 2798, 2803, 2945, 2783, 2799, 2806, 2948, 2809, 2810,
     2807, 2949, 2812, 2811, 2953, 2954, 2813, 2814, 2956, 2955, 2962, 2815,
     2957, 2958, 2963, 2979, 2968, 2959, 2966, 2982, 2969, 2970, 2967, 2983,
     2972, 2971, 2987, 2994, 2973, 2974, 2990, 2995, 3485, 2975, 2991, 2998,
     3042, 3001, 3002, 2999]
  , [     3043, 3004, 3003, 3030, 3046, 3005, 3006, 3031, 3047, 3036, 3007, 3051,
     3058, 3037, 3038, 3054, 3059, 3549, 3039, 3055, 3062, 3703, 3065, 3066,
     3063, 3721, 3068, 3067, 3575, 3724, 3069, 3070, 3711, 3725, 3581, 3071,
     3747, 3736, 3727, 3583, 3750, 3737, 3738, 3735, 3751, 3740, 3739, 3755,
     3762, 3741, 3742, 3758, 3763]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 501,
    maskSum lsU (getMask i) = i + 108 := by decide

theorem M_ok : ∀ i ∈ Finset.range 501,
    maskSum lsU (getMask i) = i + 108 := by
  intro i hi
  have hi' : i < 501 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 108 ≤ n → n ≤ 608 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 108), ?_⟩
  have h := M_ok (n - 108) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 108 ≤ n → n + 108 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 108 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 108 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (108 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581117
