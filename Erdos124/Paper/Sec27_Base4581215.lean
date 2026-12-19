import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 12, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 12, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `276` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·216 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581215

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 12, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 216

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (15, 2), (4, 4), (8, 3), (5, 4),
   (4, 5), (12, 3), (5, 5), (15, 3), (4, 6),
   (8, 4), (5, 6), (4, 7), (12, 4), (8, 5),
   (15, 4), (4, 8), (5, 7), (12, 5), (4, 9),
   (8, 6), (5, 8), (15, 5), (4, 10), (5, 9),
   (8, 7), (12, 6), (4, 11), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 491 + 216 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     661, 662, 655, 706, 665, 663, 679, 707, 668, 667, 683, 710,
     669, 670, 686, 711, 693, 671, 687, 715, 697, 695, 717, 718,
     700, 699, 726, 719, 701, 702, 727, 743, 1182, 703, 731, 747,
     1183, 733, 734, 750, 1207, 757, 735, 751, 1211, 761, 759, 1213,
     1214, 764, 763, 2119, 912, 765, 766, 2123, 913, 908, 767, 2126,
     916, 909, 910, 2127]
  , [     917, 918, 911, 962, 921, 919, 935, 963, 924, 923, 939, 966,
     925, 926, 942, 967, 949, 927, 943, 971, 953, 951, 973, 974,
     956, 955, 982, 975, 957, 958, 983, 999, 1438, 959, 987, 1003,
     1439, 989, 990, 1006, 1463, 1013, 991, 1007, 1467, 1017, 1015, 1469,
     1470, 1020, 1019, 1643, 1471, 1021, 1022, 1646, 1501, 1502, 1023, 1647,
     1525, 1503, 1519, 2255]
  , [     1529, 1527, 1659, 2279, 1532, 1531, 1662, 2283, 1533, 1534, 1663, 2286,
     1684, 1535, 1678, 2287, 1685, 1686, 1679, 1730, 1689, 1687, 1703, 1731,
     1692, 1691, 1707, 1734, 1693, 1694, 1710, 1735, 1717, 1695, 1711, 1739,
     1721, 1719, 1741, 1742, 1724, 1723, 1750, 1743, 1725, 1726, 1751, 1767,
     2461, 1727, 1755, 1771, 2485, 1757, 1758, 1774, 2489, 1781, 1759, 1775,
     2492, 1785, 1783, 2511]
  , [     2493, 1788, 1787, 2535, 1936, 1789, 1790, 2539, 1937, 1932, 1791, 2542,
     1940, 1933, 1934, 2543, 1941, 1942, 1935, 1986, 1945, 1943, 1959, 1987,
     1948, 1947, 1963, 1990, 1949, 1950, 1966, 1991, 1973, 1951, 1967, 1995,
     1977, 1975, 1997, 1998, 1980, 1979, 2006, 1999, 1981, 1982, 2007, 2023,
     2759, 1983, 2011, 2027, 2763, 2013, 2014, 2030, 2766, 2037, 2015, 2031,
     2767, 2041, 2039, 2775]
  , [     2791, 2044, 2043, 2779, 2795, 2045, 2046, 2782, 2798, 3255, 2047, 2783,
     2799, 3259, 2809, 2807, 3261, 3262, 2812, 2811]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 276,
    maskSum lsU (getMask i) = i + 216 := by decide

theorem M_ok : ∀ i ∈ Finset.range 276,
    maskSum lsU (getMask i) = i + 216 := by
  intro i hi
  have hi' : i < 276 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 216 ≤ n → n ≤ 491 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 216), ?_⟩
  have h := M_ok (n - 216) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 216 ≤ n → n + 216 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 216 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 216 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (216 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581215
