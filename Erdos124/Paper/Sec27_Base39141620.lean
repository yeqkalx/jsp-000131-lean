import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 14, 16, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 14, 16, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `446` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·255 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39141620

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 14, 16, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 255

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (14, 1), (16, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (14, 2),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (14, 1), (16, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (14, 2),
   (3, 5), (16, 2), (20, 2), (3, 6), (9, 3),
   (3, 7), (14, 3), (16, 3), (3, 8), (9, 4),
   (20, 3), (3, 9), (14, 4), (3, 10), (9, 5),
   (16, 4), (20, 4), (3, 11), (3, 12), (9, 6),
   (14, 5), (16, 5), (3, 13), (20, 5), (3, 14),
   (9, 7), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 700 + 255 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     570, 601, 510, 571, 624, 511, 614, 602, 1056, 574, 603, 618,
     575, 626, 619, 1088, 606, 1058, 632, 607, 622, 633, 630, 623,
     1072, 631, 1062, 634, 2112, 1063, 635, 642, 1097, 1074, 643, 1120,
     638, 2096, 656, 639, 646, 657, 672, 647, 1122, 650, 2098, 658,
     651, 704, 659, 674, 664, 1126, 654, 665, 662, 655, 688, 663,
     678, 666, 2134, 679]
  , [     667, 682, 713, 690, 683, 736, 670, 2154, 696, 671, 686, 697,
     694, 687, 738, 695, 2158, 698, 729, 726, 699, 752, 727, 742,
     730, 1184, 702, 731, 746, 703, 754, 747, 1216, 734, 1186, 760,
     735, 750, 761, 758, 751, 1200, 759, 1190, 762, 2240, 1191, 763,
     898, 1225, 1202, 899, 1248, 766, 2224, 912, 767, 902, 913, 928,
     903, 1250, 906, 2226]
  , [     914, 907, 960, 915, 930, 920, 1254, 910, 921, 918, 911, 944,
     919, 934, 922, 2262, 935, 923, 938, 969, 946, 939, 992, 926,
     2282, 952, 927, 942, 953, 950, 943, 994, 951, 2286, 954, 985,
     982, 955, 1008, 983, 998, 986, 1440, 958, 987, 1002, 959, 1010,
     1003, 1472, 990, 1442, 1016, 991, 1006, 1017, 1014, 1007, 1456, 1015,
     1446, 1018, 2496, 1447]
  , [     1019, 1450, 1481, 1458, 1451, 1504, 1022, 2480, 1464, 1023, 1454, 1465,
     1462, 1455, 1506, 1463, 2482, 1466, 1497, 1494, 1467, 1520, 1495, 1510,
     1498, 1561, 1470, 1499, 1514, 1471, 1522, 1515, 2518, 1502, 1563, 1528,
     1503, 1518, 1529, 1526, 1519, 2538, 1527, 1567, 1530, 1593, 1590, 1531,
     1634, 1591, 2542, 1594, 1625, 1534, 1595, 1648, 1535, 1638, 1626, 2614,
     1598, 1627, 1642, 1599]
  , [     1650, 1643, 2558, 1630, 2672, 1656, 1631, 1646, 1657, 1654, 1647, 2666,
     1655, 2674, 1658, 3136, 2654, 1659, 1666, 2655, 2670, 1667, 2678, 1662,
     3120, 1680, 1663, 1670, 1681, 1696, 1671, 2690, 1674, 3122, 1682, 1675,
     1728, 1683, 1698, 1688, 2694, 1678, 1689, 1686, 1679, 1712, 1687, 1702,
     1690, 2752, 1703, 1691, 1706, 1737, 1714, 1707, 1760, 1694, 2736, 1720,
     1695, 1710, 1721, 1718]
  , [     1711, 1762, 1719, 2738, 1722, 1753, 1750, 1723, 1776, 1751, 1766, 1754,
     2742, 1726, 1755, 1770, 1727, 1778, 1771, 2774, 1758, 2800, 1784, 1759,
     1774, 1785, 1782, 1775, 2794, 1783, 2802, 1786, 3264, 2782, 1787, 1922,
     2783, 2798, 1923, 2806, 1790, 3248, 1936, 1791, 1926, 1937, 1952, 1927,
     2946, 1930, 3250, 1938, 1931, 1984, 1939, 1954, 1944, 2950, 1934, 1945,
     1942, 1935, 1968, 1943]
  , [     1958, 1946, 3008, 1959, 1947, 1962, 1993, 1970, 1963, 2016, 1950, 2992,
     1976, 1951, 1966, 1977, 1974, 1967, 2018, 1975, 2994, 1978, 2009, 2006,
     1979, 2032, 2007, 2022, 2010, 2998, 1982, 2011, 2026, 1983, 2034, 2027,
     3030, 2014, 3056, 2040, 2015, 2030, 2041, 2038, 2031, 3050, 2039, 3058,
     2042, 3520, 3038, 2043, 3064, 3039, 3054, 3065, 3062, 2046, 3504, 3063,
     2047, 3066]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 446,
    maskSum lsU (getMask i) = i + 255 := by decide

theorem M_ok : ∀ i ∈ Finset.range 446,
    maskSum lsU (getMask i) = i + 255 := by
  intro i hi
  have hi' : i < 446 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 255 ≤ n → n ≤ 700 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 255), ?_⟩
  have h := M_ok (n - 255) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 255 ≤ n → n + 255 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 255 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 255 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (255 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39141620
