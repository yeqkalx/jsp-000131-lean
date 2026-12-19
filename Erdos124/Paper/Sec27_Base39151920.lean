import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 15, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 15, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `428` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·333 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39151920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 15, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 333

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (15, 1), (19, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (15, 2),
   (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (15, 1), (19, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (15, 2),
   (3, 5), (19, 2), (20, 2), (3, 6), (9, 3),
   (3, 7), (15, 3), (3, 8), (9, 4), (19, 3),
   (20, 3), (3, 9), (15, 4), (3, 10), (9, 5),
   (19, 4), (20, 4), (3, 11), (3, 12), (9, 6),
   (15, 5), (3, 13), (19, 5), (20, 5), (3, 14),
   (9, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 760 + 333 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     651, 658, 674, 705, 659, 675, 654, 664, 680, 655, 662, 678,
     688, 663, 679, 689, 666, 682, 710, 667, 683, 690, 721, 737,
     691, 670, 686, 696, 671, 687, 694, 723, 739, 695, 728, 744,
     698, 726, 742, 699, 727, 743, 753, 730, 746, 702, 731, 747,
     703, 1235, 1251, 755, 734, 750, 760, 735, 751, 758, 1239, 1255,
     759, 1242, 1258, 762]
  , [     1243, 1259, 763, 2096, 2071, 904, 1246, 1262, 766, 912, 928, 767,
     913, 929, 906, 2099, 2078, 907, 914, 930, 961, 915, 931, 910,
     920, 936, 911, 918, 934, 944, 919, 935, 945, 922, 938, 966,
     923, 939, 946, 977, 993, 947, 926, 942, 952, 927, 943, 950,
     979, 995, 951, 984, 1000, 954, 982, 998, 955, 983, 999, 1009,
     986, 1002, 958, 987]
  , [     1003, 959, 1491, 1507, 1011, 990, 1006, 1016, 991, 1007, 1014, 1495,
     1511, 1015, 1498, 1514, 1018, 1499, 1515, 1019, 2224, 2199, 1523, 1502,
     1518, 1022, 1503, 1519, 1023, 1553, 1569, 1527, 2227, 2206, 1530, 1554,
     1570, 1531, 1555, 1571, 1550, 1560, 1576, 1534, 1558, 1574, 1535, 1559,
     1575, 1585, 1562, 1578, 1606, 1563, 1579, 1586, 1617, 1633, 1587, 1566,
     1582, 1592, 1567, 1583]
  , [     1590, 1619, 1635, 1591, 1624, 1640, 1594, 1622, 1638, 1595, 1623, 1639,
     1649, 1626, 1642, 1598, 1627, 1643, 1599, 2303, 2449, 1651, 1630, 1646,
     1656, 1631, 1647, 1654, 2497, 2451, 1655, 2446, 2456, 1658, 2447, 2454,
     1659, 2480, 2455, 1672, 2481, 2458, 1662, 1680, 1696, 1663, 1681, 1697,
     1674, 2483, 2462, 1675, 1682, 1698, 1729, 1683, 1699, 1678, 1688, 1704,
     1679, 1686, 1702, 1712]
  , [     1687, 1703, 1713, 1690, 1706, 1734, 1691, 1707, 1714, 1745, 1761, 1715,
     1694, 1710, 1720, 1695, 1711, 1718, 1747, 1763, 1719, 1752, 1768, 1722,
     1750, 1766, 1723, 1751, 1767, 1777, 1754, 1770, 1726, 1755, 1771, 1727,
     2559, 2583, 1779, 1758, 1774, 1784, 1759, 1775, 1782, 2610, 2641, 1783,
     2611, 2590, 1786, 2616, 2591, 1787, 2614, 2643, 1928, 2615, 2648, 1790,
     1936, 1952, 1791, 1937]
  , [     1953, 1930, 2673, 2650, 1931, 1938, 1954, 1985, 1939, 1955, 1934, 1944,
     1960, 1935, 1942, 1958, 1968, 1943, 1959, 1969, 1946, 1962, 1990, 1947,
     1963, 1970, 2001, 2017, 1971, 1950, 1966, 1976, 1951, 1967, 1974, 2003,
     2019, 1975, 2008, 2024, 1978, 2006, 2022, 1979, 2007, 2023, 2033, 2010,
     2026, 1982, 2011, 2027, 1983, 2736, 2711, 2035, 2014, 2030, 2040, 2015,
     2031, 2038, 2738, 2769]
  , [     2039, 2739, 2718, 2042, 2744, 2719, 2043, 2742, 2771, 2787, 2743, 2776,
     2046, 2746, 2774, 2047, 2747, 2775, 2791, 2801, 2778, 2794, 2750, 2779,
     2795, 2751, 3283, 3299, 2803, 2782, 2798, 2808, 2783, 2799, 2806, 3287,
     3303, 2807, 3290, 3306, 2810, 3291, 3307, 2811]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 428,
    maskSum lsU (getMask i) = i + 333 := by decide

theorem M_ok : ∀ i ∈ Finset.range 428,
    maskSum lsU (getMask i) = i + 333 := by
  intro i hi
  have hi' : i < 428 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 333 ≤ n → n ≤ 760 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 333), ?_⟩
  have h := M_ok (n - 333) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 333 ≤ n → n + 333 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 333 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 333 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (333 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39151920
