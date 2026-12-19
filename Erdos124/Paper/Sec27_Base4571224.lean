import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 12, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 12, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `452` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·140 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571224

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 12, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 140

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (12, 1), (4, 2),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (12, 2), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (12, 1), (4, 2),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (12, 2), (4, 4), (7, 3), (24, 2), (5, 4),
   (4, 5), (12, 3), (7, 4), (5, 5), (4, 6),
   (24, 3), (5, 6), (4, 7), (7, 5), (12, 4),
   (4, 8), (5, 7), (7, 6), (12, 5), (4, 9),
   (24, 4), (5, 8), (7, 7), (4, 10), (5, 9),
   (12, 6), (4, 11), (7, 8), (24, 5), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 591 + 140 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     373, 367, 255, 450, 420, 375, 378, 451, 380, 422, 379, 1028,
     381, 382, 426, 458, 428, 383, 427, 459, 429, 430, 435, 467,
     437, 431, 463, 482, 556, 439, 442, 474, 444, 476, 443, 475,
     445, 446, 478, 490, 1062, 447, 479, 491, 572, 493, 494, 499,
     573, 501, 495, 618, 1070, 575, 503, 506, 772, 508, 622, 507,
     773, 509, 510, 674]
  , [     706, 676, 511, 634, 707, 636, 678, 635, 781, 637, 638, 682,
     714, 684, 639, 683, 715, 685, 686, 691, 723, 693, 687, 719,
     738, 798, 695, 698, 730, 700, 732, 699, 731, 701, 702, 734,
     746, 815, 703, 735, 747, 823, 749, 750, 755, 860, 757, 751,
     829, 830, 862, 759, 762, 831, 764, 875, 763, 877, 765, 766,
     1335, 885, 879, 767]
  , [     962, 932, 887, 890, 963, 892, 934, 891, 1343, 893, 894, 938,
     970, 940, 895, 939, 971, 941, 942, 947, 979, 949, 943, 975,
     994, 1446, 951, 954, 986, 956, 988, 955, 987, 957, 958, 990,
     1002, 1454, 959, 991, 1003, 1455, 1005, 1006, 1011, 1463, 1013, 1007,
     1468, 1500, 1467, 1015, 1018, 1470, 1020, 1514, 1019, 1471, 1021, 1022,
     1596, 1517, 1518, 1023]
  , [     1597, 1525, 1519, 1642, 2212, 1599, 1527, 1530, 1796, 1532, 1646, 1531,
     1797, 1533, 1534, 1698, 1730, 1700, 1535, 1658, 1731, 1660, 1702, 1659,
     1805, 1661, 1662, 1706, 1738, 1708, 1663, 1707, 1739, 1709, 1710, 1715,
     1747, 1717, 1711, 1743, 1762, 1822, 1719, 1722, 1754, 1724, 1756, 1723,
     1755, 1725, 1726, 1758, 1770, 1839, 1727, 1759, 1771, 1847, 1773, 1774,
     1779, 1884, 1781, 1775]
  , [     1853, 1854, 1886, 1783, 1786, 1855, 1788, 1899, 1787, 1901, 1789, 1790,
     2429, 1909, 1903, 1791, 1986, 1956, 1911, 1914, 1987, 1916, 1958, 1915,
     2485, 1917, 1918, 1962, 1994, 1964, 1919, 1963, 1995, 1965, 1966, 1971,
     2003, 1973, 1967, 1999, 2018, 2495, 1975, 1978, 2010, 1980, 2012, 1979,
     2011, 1981, 1982, 2014, 2026, 2623, 1983, 2015, 2027, 2556, 2029, 2030,
     2035, 2557, 2037, 2031]
  , [     2754, 2724, 2559, 2039, 2042, 2684, 2044, 2683, 2043, 2685, 2045, 2046,
     2762, 2732, 2687, 2047, 2763, 2733, 2734, 2739, 2771, 2741, 2735, 2767,
     2786, 2846, 2743, 2746, 2778, 2748, 2780, 2747, 2779, 2749, 2750, 2782,
     2794, 2863, 2751, 2783, 2795, 2871, 2797, 2798, 2803, 2908, 2805, 2799,
     2877, 2878, 2910, 2807, 2810, 2879, 2812, 2923, 2811, 2925, 2813, 2814,
     3383, 2933, 2927, 2815]
  , [     3010, 2980, 2935, 2938, 3011, 2940, 2982, 2939, 3391, 2941, 2942, 2986,
     3018, 2988, 2943, 2987, 3019, 2989, 2990, 2995, 3027, 2997, 2991, 3023,
     3042, 3494, 2999, 3002, 3034, 3004, 3036, 3003, 3035, 3005, 3006, 3038,
     3050, 3502, 3007, 3039, 3051, 3503, 3053, 3054, 3059, 3511, 3061, 3055,
     3516, 3548, 3515, 3063, 3066, 3518, 3068, 3562, 3067, 3519, 3069, 3070,
     3644, 3565, 3566, 3071]
  , [     3645, 3573, 3567, 3690]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 452,
    maskSum lsU (getMask i) = i + 140 := by decide

theorem M_ok : ∀ i ∈ Finset.range 452,
    maskSum lsU (getMask i) = i + 140 := by
  intro i hi
  have hi' : i < 452 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 140 ≤ n → n ≤ 591 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 140), ?_⟩
  have h := M_ok (n - 140) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 140 ≤ n → n + 140 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 140 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 140 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (140 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571224
