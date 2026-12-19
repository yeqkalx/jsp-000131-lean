import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `383` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·212 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 212

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (12, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (12, 2),
   (13, 2), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (12, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (12, 2),
   (13, 2), (4, 4), (7, 3), (8, 3), (4, 5),
   (12, 3), (13, 3), (7, 4), (4, 6), (8, 4),
   (4, 7), (7, 5), (12, 4), (13, 4), (8, 5),
   (4, 8), (7, 6), (12, 5), (4, 9), (8, 6),
   (13, 5), (7, 7), (4, 10), (8, 7), (12, 6),
   (4, 11), (13, 6), (7, 8)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 594 + 212 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     487, 475, 477, 642, 491, 478, 501, 643, 494, 479, 505, 646,
     495, 503, 508, 647, 615, 507, 509, 651, 619, 510, 629, 654,
     622, 511, 633, 655, 623, 631, 636, 679, 667, 635, 637, 683,
     670, 638, 1111, 686, 671, 639, 1115, 687, 695, 700, 1118, 1141,
     699, 701, 1119, 1145, 702, 708, 1143, 1148, 703, 709, 720, 1149,
     710, 713, 721, 2055]
  , [     711, 716, 724, 898, 715, 717, 725, 899, 718, 726, 729, 902,
     719, 727, 732, 903, 743, 731, 733, 907, 747, 734, 757, 910,
     750, 735, 761, 911, 751, 759, 764, 935, 923, 763, 765, 939,
     926, 766, 1239, 942, 927, 767, 1243, 943, 951, 956, 1246, 1269,
     955, 957, 1247, 1273, 958, 964, 1271, 1276, 959, 965, 976, 1277,
     966, 969, 977, 2183]
  , [     967, 972, 980, 2187, 971, 973, 981, 2190, 974, 982, 985, 2191,
     975, 983, 988, 2215, 999, 987, 989, 1488, 1003, 990, 1013, 1489,
     1006, 991, 1017, 1492, 1007, 1015, 1020, 1493, 2235, 1019, 1021, 1497,
     2238, 1022, 1495, 1500, 2239, 1023, 1499, 1501, 1666, 1515, 1502, 1525,
     1667, 1518, 1503, 1529, 1670, 1519, 1527, 1532, 1671, 1639, 1531, 1533,
     1675, 1643, 1534, 1653]
  , [     1678, 1646, 1535, 1657, 1679, 1647, 1655, 1660, 1703, 1691, 1659, 1661,
     1707, 1694, 1662, 2471, 1710, 1695, 1663, 2475, 1711, 1719, 1724, 2478,
     2463, 1723, 1725, 2479, 2487, 1726, 1732, 2599, 2491, 1727, 1733, 1744,
     2494, 1734, 1737, 1745, 2495, 1735, 1740, 1748, 1922, 1739, 1741, 1749,
     1923, 1742, 1750, 1753, 1926, 1743, 1751, 1756, 1927, 1767, 1755, 1757,
     1931, 1771, 1758, 1781]
  , [     1934, 1774, 1759, 1785, 1935, 1775, 1783, 1788, 1959, 1947, 1787, 1789,
     1963, 1950, 1790, 2695, 1966, 1951, 1791, 2699, 1967, 1975, 1980, 2702,
     2670, 1979, 1981, 2703, 2671, 1982, 1988, 2727, 2715, 1983, 1989, 2000,
     2718, 1990, 1993, 2001, 2719, 1991, 1996, 2004, 2743, 1995, 1997, 2005,
     2747, 1998, 2006, 2009, 2750, 1999, 2007, 2012, 2751, 2023, 2011, 2013,
     2758, 2027, 2014, 2037]
  , [     2759, 2030, 2015, 2041, 2763, 2031, 2039, 2044, 2766, 2774, 2043, 2045,
     2767, 2775, 2046, 2951, 2791, 2779, 2047, 2955, 2795, 2782, 2805, 2958,
     2798, 2783, 2809, 2959, 2799, 2807, 2812, 2983, 2971, 2811, 2813, 2987,
     2974, 2814, 3287, 2990, 2975, 2815, 3291, 2991, 2999, 3004, 3294, 3317,
     3003, 3005, 3295, 3321, 3006, 3012, 3319, 3324, 3007, 3013, 3024, 3325,
     3014, 3017, 3025]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 383,
    maskSum lsU (getMask i) = i + 212 := by decide

theorem M_ok : ∀ i ∈ Finset.range 383,
    maskSum lsU (getMask i) = i + 212 := by
  intro i hi
  have hi' : i < 383 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 212 ≤ n → n ≤ 594 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 212), ?_⟩
  have h := M_ok (n - 212) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 212 ≤ n → n + 212 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 212 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 212 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (212 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781213
