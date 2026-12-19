import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `474` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·156 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 156

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (13, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (12, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (13, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (12, 2),
   (13, 2), (3, 5), (4, 4), (3, 6), (4, 5),
   (12, 3), (3, 7), (13, 3), (4, 6), (3, 8),
   (4, 7), (3, 9), (12, 4), (13, 4), (3, 10),
   (4, 8), (3, 11), (12, 5), (4, 9), (13, 5),
   (3, 12), (4, 10), (3, 13), (12, 6), (4, 11),
   (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 629 + 156 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     379, 389, 380, 521, 393, 381, 382, 523, 395, 383, 396, 404,
     419, 397, 398, 406, 448, 399, 407, 449, 425, 411, 434, 412,
     427, 435, 413, 414, 453, 429, 415, 438, 455, 431, 439, 459,
     467, 443, 468, 444, 461, 462, 445, 446, 463, 471, 447, 489,
     475, 498, 476, 491, 499, 477, 478, 621, 493, 479, 502, 623,
     495, 503, 1108, 635]
  , [     507, 636, 508, 649, 637, 509, 510, 651, 639, 511, 660, 675,
     653, 654, 662, 704, 655, 663, 705, 681, 667, 690, 668, 683,
     691, 669, 670, 709, 685, 671, 694, 711, 687, 695, 715, 723,
     699, 724, 700, 717, 718, 701, 702, 719, 727, 703, 745, 731,
     754, 732, 747, 755, 733, 734, 852, 749, 735, 758, 829, 751,
     759, 855, 831, 763]
  , [     859, 764, 860, 875, 765, 766, 862, 1257, 767, 863, 886, 1259,
     879, 887, 900, 1364, 891, 901, 892, 1341, 905, 893, 894, 1343,
     907, 895, 908, 916, 931, 909, 910, 918, 960, 911, 919, 961,
     937, 923, 946, 924, 939, 947, 925, 926, 965, 941, 927, 950,
     967, 943, 951, 971, 979, 955, 980, 956, 973, 974, 957, 958,
     975, 983, 959, 1001]
  , [     987, 1010, 988, 1003, 1011, 989, 990, 1439, 1005, 991, 1014, 1463,
     1007, 1015, 1467, 1492, 1019, 1485, 1020, 1469, 1470, 1021, 1022, 1471,
     1513, 1023, 1522, 1500, 1515, 1523, 1501, 1502, 1645, 1517, 1503, 1526,
     1647, 1519, 1527, 2301, 1659, 1531, 1660, 1532, 1673, 1661, 1533, 1534,
     1675, 1663, 1535, 1684, 1699, 1677, 1678, 1686, 1728, 1679, 1687, 1729,
     1705, 1691, 1714, 1692]
  , [     1707, 1715, 1693, 1694, 1733, 1709, 1695, 1718, 1735, 1711, 1719, 1739,
     1747, 1723, 1748, 1724, 1741, 1742, 1725, 1726, 1743, 1751, 1727, 1769,
     1755, 1778, 1756, 1771, 1779, 1757, 1758, 1876, 1773, 1759, 1782, 1853,
     1775, 1783, 1879, 1855, 1787, 1883, 1788, 1884, 1899, 1789, 1790, 1886,
     2551, 1791, 1887, 1910, 2684, 1903, 1911, 1924, 2557, 1915, 1925, 1916,
     2559, 1929, 1917, 1918]
  , [     2702, 1931, 1919, 1932, 1940, 1955, 1933, 1934, 1942, 1984, 1935, 1943,
     1985, 1961, 1947, 1970, 1948, 1963, 1971, 1949, 1950, 1989, 1965, 1951,
     1974, 1991, 1967, 1975, 1995, 2003, 1979, 2004, 1980, 1997, 1998, 1981,
     1982, 1999, 2007, 1983, 2025, 2011, 2034, 2012, 2027, 2035, 2013, 2014,
     2903, 2029, 2015, 2038, 2812, 2031, 2039, 2813, 2814, 2043, 3305, 2044,
     2911, 2934, 2045, 2046]
  , [     2935, 2948, 2047, 2939, 2949, 2940, 3389, 2953, 2941, 2942, 3391, 2955,
     2943, 2956, 2964, 2979, 2957, 2958, 2966, 3008, 2959, 2967, 3009, 2985,
     2971, 2994, 2972, 2987, 2995, 2973, 2974, 3013, 2989, 2975, 2998, 3015,
     2991, 2999, 3019, 3027, 3003, 3028, 3004, 3021, 3022, 3005, 3006, 3023,
     3031, 3007, 3049, 3035, 3058, 3036, 3051, 3059, 3037, 3038, 3487, 3053,
     3039, 3062, 3511, 3055]
  , [     3063, 3515, 3540, 3067, 3533, 3068, 3517, 3518, 3069, 3070, 3519, 3561,
     3071, 3570, 3548, 3563, 3571, 3549, 3550, 3693, 3565, 3551, 3574, 3695,
     3567, 3575]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 474,
    maskSum lsU (getMask i) = i + 156 := by decide

theorem M_ok : ∀ i ∈ Finset.range 474,
    maskSum lsU (getMask i) = i + 156 := by
  intro i hi
  have hi' : i < 474 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 156 ≤ n → n ≤ 629 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 156), ?_⟩
  have h := M_ok (n - 156) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 156 ≤ n → n + 156 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 156 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 156 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (156 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 12, 13}`. -/
def D₁ : Finset ℕ := {3, 4, 12, 13}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 133 / 132 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 661 / 132 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341213
