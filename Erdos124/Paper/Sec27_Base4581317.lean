import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 13, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 13, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `315` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·226 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581317

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 13, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 226

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2), (4, 4), (17, 2), (8, 3), (5, 4),
   (4, 5), (13, 3), (5, 5), (4, 6), (8, 4),
   (17, 3), (5, 6), (4, 7), (13, 4), (8, 5),
   (4, 8), (5, 7), (17, 4), (4, 9), (8, 6),
   (13, 5), (5, 8), (4, 10), (17, 5), (5, 9),
   (8, 7), (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 540 + 226 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     668, 667, 683, 1130, 669, 670, 686, 1131, 693, 671, 687, 1134,
     724, 695, 698, 1135, 725, 700, 699, 1146, 1158, 701, 702, 746,
     1159, 732, 703, 747, 1164, 733, 734, 750, 898, 757, 735, 751,
     899, 1167, 759, 762, 902, 1178, 764, 763, 903, 906, 765, 766,
     908, 907, 1198, 767, 909, 910, 1199, 917, 918, 911, 1210, 2070,
     919, 922, 938, 2071]
  , [     924, 923, 939, 1258, 925, 926, 942, 1259, 949, 927, 943, 1262,
     980, 951, 954, 1263, 981, 956, 955, 1274, 1414, 957, 958, 1002,
     1415, 988, 959, 1003, 1420, 989, 990, 1006, 1421, 1013, 991, 1007,
     1430, 1423, 1015, 1018, 1431, 1434, 1020, 1019, 1436, 1435, 1021, 1022,
     1437, 1438, 1454, 1023, 1461, 1439, 1455, 1594, 1492, 1463, 1466, 1595,
     1493, 1468, 1467, 1598]
  , [     1642, 1469, 1470, 1514, 1643, 1500, 1471, 1515, 1646, 1501, 1502, 1518,
     1647, 1525, 1503, 1519, 1658, 1670, 1527, 1530, 1659, 1671, 1532, 1531,
     1662, 1676, 1533, 1534, 1663, 1677, 1678, 1535, 1685, 1686, 1679, 2434,
     2293, 1687, 1690, 1706, 2566, 1692, 1691, 1707, 2567, 1693, 1694, 1710,
     2442, 1717, 1695, 1711, 2443, 1748, 1719, 1722, 2446, 1749, 1724, 1723,
     2447, 2586, 1725, 1726]
  , [     1770, 2474, 1756, 1727, 1771, 2475, 1757, 1758, 1774, 1922, 1781, 1759,
     1775, 1923, 2618, 1783, 1786, 1926, 2619, 1788, 1787, 1927, 1930, 1789,
     1790, 1932, 1931, 2667, 1791, 1933, 1934, 2670, 1941, 1942, 1935, 2671,
     2549, 1943, 1946, 1962, 2694, 1948, 1947, 1963, 2695, 1949, 1950, 1966,
     2700, 1973, 1951, 1967, 2701, 2004, 1975, 1978, 2710, 2005, 1980, 1979,
     2711, 2714, 1981, 1982]
  , [     2026, 2715, 2012, 1983, 2027, 2718, 2013, 2014, 2030, 2719, 2037, 2015,
     2031, 2743, 2746, 2039, 2042, 2748, 2747, 2044, 2043, 2749, 2750, 2045,
     2046, 2780, 2751, 2795, 2047, 2781, 2782, 2798, 2946, 2805, 2783, 2799,
     2947, 3215, 2807, 2810, 2950, 3226, 2812, 2811, 2951, 2954, 2813, 2814,
     2956, 2955, 3246, 2815, 2957, 2958, 3247, 2965, 2966, 2959, 3258]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 315,
    maskSum lsU (getMask i) = i + 226 := by decide

theorem M_ok : ∀ i ∈ Finset.range 315,
    maskSum lsU (getMask i) = i + 226 := by
  intro i hi
  have hi' : i < 315 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 226 ≤ n → n ≤ 540 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 226), ?_⟩
  have h := M_ok (n - 226) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 226 ≤ n → n + 226 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 226 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 226 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (226 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581317
