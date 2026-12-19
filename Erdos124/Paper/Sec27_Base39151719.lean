import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 15, 17, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 15, 17, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `517` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·251 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39151719

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 15, 17, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 251

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (15, 1), (17, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (15, 2),
   (3, 5), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (15, 1), (17, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (15, 2),
   (3, 5), (17, 2), (19, 2), (3, 6), (9, 3),
   (3, 7), (15, 3), (17, 3), (3, 8), (9, 4),
   (19, 3), (3, 9), (15, 4), (3, 10), (9, 5),
   (17, 4), (19, 4), (3, 11), (3, 12), (9, 6),
   (15, 5), (17, 5), (3, 13), (19, 5), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 767 + 251 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     530, 507, 546, 531, 577, 547, 536, 510, 552, 534, 511, 550,
     535, 561, 551, 538, 584, 554, 539, 562, 555, 593, 563, 609,
     542, 568, 558, 543, 566, 559, 595, 567, 611, 600, 570, 616,
     598, 571, 614, 599, 625, 615, 602, 574, 618, 603, 575, 619,
     1107, 627, 1123, 606, 632, 622, 607, 630, 623, 1111, 631, 1127,
     1114, 634, 1130, 1115]
  , [     635, 1131, 2082, 643, 2113, 1118, 638, 1134, 656, 639, 672, 657,
     647, 673, 2087, 650, 2120, 658, 651, 674, 659, 705, 675, 664,
     654, 680, 662, 655, 678, 663, 689, 679, 666, 712, 682, 667,
     690, 683, 721, 691, 737, 670, 696, 686, 671, 694, 687, 723,
     695, 739, 728, 698, 744, 726, 699, 742, 727, 753, 743, 730,
     702, 746, 731, 703]
  , [     747, 1235, 755, 1251, 734, 760, 750, 735, 758, 751, 1239, 759,
     1255, 1242, 762, 1258, 1243, 763, 1259, 2210, 899, 2241, 1246, 766,
     1262, 912, 767, 928, 913, 903, 929, 2215, 906, 2248, 914, 907,
     930, 915, 961, 931, 920, 910, 936, 918, 911, 934, 919, 945,
     935, 922, 968, 938, 923, 946, 939, 977, 947, 993, 926, 952,
     942, 927, 950, 943]
  , [     979, 951, 995, 984, 954, 1000, 982, 955, 998, 983, 1009, 999,
     986, 958, 1002, 987, 959, 1003, 1491, 1011, 1507, 990, 1016, 1006,
     991, 1014, 1007, 1495, 1015, 1511, 1498, 1018, 1514, 1499, 1019, 1515,
     2466, 1523, 2497, 1502, 1022, 1518, 1503, 1023, 1519, 1553, 1527, 1569,
     2471, 1530, 2504, 1554, 1531, 1570, 1555, 1601, 1571, 1560, 1534, 1576,
     1558, 1535, 1574, 1559]
  , [     1585, 1575, 1562, 1608, 1578, 1563, 1586, 1579, 1617, 1587, 1633, 1566,
     1592, 1582, 1567, 1590, 1583, 1619, 1591, 1635, 1624, 1594, 1640, 1622,
     1595, 1638, 1623, 1649, 1639, 1626, 1598, 1642, 1627, 1599, 1643, 2594,
     1651, 2625, 1630, 1656, 1646, 1631, 1654, 1647, 2598, 1655, 2609, 2599,
     1658, 2632, 2602, 1659, 2610, 2603, 1667, 2611, 2657, 1662, 2616, 1680,
     1663, 1696, 1681, 1671]
  , [     1697, 2659, 1674, 2618, 1682, 1675, 1698, 1683, 1729, 1699, 1688, 1678,
     1704, 1686, 1679, 1702, 1687, 1713, 1703, 1690, 1736, 1706, 1691, 1714,
     1707, 1745, 1715, 1761, 1694, 1720, 1710, 1695, 1718, 1711, 1747, 1719,
     1763, 1752, 1722, 1768, 1750, 1723, 1766, 1751, 1777, 1767, 1754, 1726,
     1770, 1755, 1727, 1771, 2722, 1779, 2753, 1758, 1784, 1774, 1759, 1782,
     1775, 2726, 1783, 2737]
  , [     2727, 1786, 2760, 2730, 1787, 2738, 2731, 1923, 2739, 2785, 1790, 2744,
     1936, 1791, 1952, 1937, 1927, 1953, 2787, 1930, 2746, 1938, 1931, 1954,
     1939, 1985, 1955, 1944, 1934, 1960, 1942, 1935, 1958, 1943, 1969, 1959,
     1946, 1992, 1962, 1947, 1970, 1963, 2001, 1971, 2017, 1950, 1976, 1966,
     1951, 1974, 1967, 2003, 1975, 2019, 2008, 1978, 2024, 2006, 1979, 2022,
     2007, 2033, 2023, 2010]
  , [     1982, 2026, 2011, 1983, 2027, 2978, 2035, 3009, 2014, 2040, 2030, 2015,
     2038, 2031, 2982, 2039, 2993, 2983, 2042, 3016, 2986, 2043, 2994, 2987,
     3025, 2995, 3041, 2046, 3000, 2990, 2047, 2998, 2991, 3027, 2999, 3043,
     3032, 3002, 3048, 3030, 3003, 3046, 3031, 3057, 3047, 3034, 3006, 3050,
     3035, 3007, 3051, 3539, 3059, 3555, 3038, 3064, 3054, 3039, 3062, 3055,
     3543, 3063, 3559, 3546]
  , [     3066, 3562, 3547, 3067, 3563]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 517,
    maskSum lsU (getMask i) = i + 251 := by decide

theorem M_ok : ∀ i ∈ Finset.range 517,
    maskSum lsU (getMask i) = i + 251 := by
  intro i hi
  have hi' : i < 517 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 251 ≤ n → n ≤ 767 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 251), ?_⟩
  have h := M_ok (n - 251) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 251 ≤ n → n + 251 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 251 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 251 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (251 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39151719
