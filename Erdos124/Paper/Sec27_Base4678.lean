import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 8}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 8}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `546` entries for the `12` smallest labels of the row; the remaining
`23` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·262 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4678

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 8}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 262

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (8, 1), (4, 2),
   (6, 2), (7, 2), (4, 3), (8, 2), (6, 3),
   (4, 4), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (8, 1), (4, 2),
   (6, 2), (7, 2), (4, 3), (8, 2), (6, 3),
   (4, 4), (7, 3), (8, 3), (4, 5), (6, 4),
   (7, 4), (4, 6), (8, 4), (6, 5), (4, 7),
   (7, 5), (8, 5), (6, 6), (4, 8), (7, 6),
   (4, 9), (8, 6), (6, 7), (7, 7), (4, 10),
   (6, 8), (8, 7), (4, 11), (7, 8), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 807 + 262 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     547, 549, 553, 550, 554, 556, 560, 551, 555, 557, 561, 558,
     562, 564, 568, 559, 563, 565, 569, 566, 570, 572, 589, 567,
     571, 573, 596, 574, 591, 595, 597, 575, 598, 602, 604, 647,
     599, 603, 605, 608, 606, 660, 664, 609, 607, 610, 612, 616,
     666, 611, 613, 617, 614, 618, 620, 624, 615, 619, 621, 625,
     622, 626, 628, 632]
  , [     623, 627, 629, 633, 630, 634, 636, 679, 631, 635, 637, 686,
     638, 692, 696, 687, 639, 693, 697, 694, 698, 700, 717, 695,
     699, 701, 724, 702, 719, 723, 725, 703, 726, 730, 732, 903,
     727, 731, 733, 736, 734, 916, 920, 737, 735, 738, 740, 744,
     922, 739, 741, 745, 742, 746, 748, 752, 743, 747, 749, 753,
     750, 754, 756, 760]
  , [     751, 755, 757, 761, 758, 762, 764, 935, 759, 763, 765, 942,
     766, 948, 952, 943, 767, 949, 953, 950, 954, 956, 973, 951,
     955, 957, 980, 958, 975, 979, 981, 959, 982, 986, 988, 1265,
     983, 987, 989, 992, 990, 1267, 1269, 993, 991, 994, 996, 1000,
     1271, 995, 997, 1001, 998, 1002, 1004, 1008, 999, 1003, 1005, 1009,
     1006, 1010, 1012, 1016]
  , [     1007, 1011, 1013, 1017, 1014, 1018, 1020, 1471, 1015, 1019, 1021, 2174,
     1022, 1499, 1501, 1504, 1023, 2233, 1536, 1505, 1503, 1506, 1508, 1512,
     1538, 1507, 1509, 1513, 1510, 1514, 1516, 1520, 1511, 1515, 1517, 1521,
     1518, 1522, 1524, 1528, 1519, 1523, 1525, 1529, 1526, 1530, 1532, 1558,
     1527, 1531, 1533, 1559, 1534, 1565, 1568, 1566, 1535, 2285, 1569, 1567,
     1570, 1572, 1576, 2287]
  , [     1571, 1573, 1577, 1574, 1578, 1580, 1584, 1575, 1579, 1581, 1585, 1582,
     1586, 1588, 1592, 1583, 1587, 1589, 1593, 1590, 1594, 1596, 1613, 1591,
     1595, 1597, 1620, 1598, 1615, 1619, 1621, 1599, 1622, 1626, 1628, 1671,
     1623, 1627, 1629, 1632, 1630, 1684, 1688, 1633, 1631, 1634, 1636, 1640,
     1690, 1635, 1637, 1641, 1638, 1642, 1644, 1648, 1639, 1643, 1645, 1649,
     1646, 1650, 1652, 1656]
  , [     1647, 1651, 1653, 1657, 1654, 1658, 1660, 1703, 1655, 1659, 1661, 1710,
     1662, 1716, 1720, 1711, 1663, 1717, 1721, 1718, 1722, 1724, 1741, 1719,
     1723, 1725, 1748, 1726, 1743, 1747, 1749, 1727, 1750, 1754, 1756, 1927,
     1751, 1755, 1757, 1760, 1758, 1940, 1944, 1761, 1759, 1762, 1764, 1768,
     1946, 1763, 1765, 1769, 1766, 1770, 1772, 1776, 1767, 1771, 1773, 1777,
     1774, 1778, 1780, 1784]
  , [     1775, 1779, 1781, 1785, 1782, 1786, 1788, 1959, 1783, 1787, 1789, 1966,
     1790, 1972, 1976, 1967, 1791, 1973, 1977, 1974, 1978, 1980, 1997, 1975,
     1979, 1981, 2004, 1982, 1999, 2003, 2005, 1983, 2006, 2010, 2012, 2686,
     2007, 2011, 2013, 2016, 2014, 2745, 2742, 2017, 2015, 2018, 2020, 2024,
     2749, 2019, 2021, 2025, 2022, 2026, 2028, 2032, 2023, 2027, 2029, 2033,
     2030, 2034, 2036, 2040]
  , [     2031, 2035, 2037, 2041, 2038, 2042, 2044, 2970, 2039, 2043, 2045, 2790,
     2046, 2796, 2800, 2791, 2047, 2797, 2801, 2798, 2802, 2804, 2808, 2799,
     2803, 2805, 2809, 2806, 2810, 2812, 2983, 2807, 2811, 2813, 2990, 2814,
     2996, 3000, 2991, 2815, 2997, 3001, 2998, 3002, 3004, 3021, 2999, 3003,
     3005, 3028, 3006, 3023, 3027, 3029, 3007, 3030, 3034, 3036, 3313, 3031,
     3035, 3037, 3040, 3038]
  , [     3315, 3317, 3041, 3039, 3042, 3044, 3048, 3319, 3043, 3045, 3049, 3046,
     3050, 3052, 3056, 3047, 3051, 3053, 3057, 3054, 3058, 3060, 3064, 3055,
     3059, 3061, 3065, 3062, 3066, 3068, 3519, 3063, 3067, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 546,
    maskSum lsU (getMask i) = i + 262 := by decide

theorem M_ok : ∀ i ∈ Finset.range 546,
    maskSum lsU (getMask i) = i + 262 := by
  intro i hi
  have hi' : i < 546 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 262 ≤ n → n ≤ 807 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 262), ?_⟩
  have h := M_ok (n - 262) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 262 ≤ n → n + 262 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 262 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 262 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (262 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4678
