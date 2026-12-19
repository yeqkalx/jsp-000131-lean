import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `416` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·220 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4671319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 220

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (13, 1), (4, 2),
   (19, 1), (6, 2), (7, 2), (4, 3), (13, 2),
   (6, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (13, 1), (4, 2),
   (19, 1), (6, 2), (7, 2), (4, 3), (13, 2),
   (6, 3), (4, 4), (7, 3), (19, 2), (4, 5),
   (6, 4), (13, 3), (7, 4), (4, 6), (19, 3),
   (6, 5), (4, 7), (7, 5), (13, 4), (6, 6),
   (4, 8), (7, 6), (19, 4), (4, 9), (6, 7),
   (13, 5), (7, 7), (4, 10), (6, 8), (19, 5),
   (4, 11), (13, 6), (7, 8), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 635 + 220 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1025, 567, 583, 570, 572, 588, 1027, 571, 573, 589, 574, 590,
     597, 768, 575, 591, 1036, 614, 599, 770, 602, 604, 653, 618,
     603, 605, 626, 606, 621, 784, 622, 607, 778, 630, 623, 786,
     682, 631, 669, 634, 636, 685, 790, 635, 637, 709, 638, 687,
     794, 796, 639, 711, 698, 700, 716, 798, 699, 701, 717, 702,
     718, 725, 815, 703]
  , [     719, 823, 742, 727, 828, 730, 732, 827, 746, 731, 733, 754,
     734, 749, 831, 750, 735, 870, 758, 751, 858, 860, 759, 874,
     762, 764, 882, 862, 763, 765, 878, 766, 1308, 886, 879, 767,
     938, 887, 925, 890, 892, 941, 1214, 891, 893, 965, 894, 943,
     1335, 1254, 895, 967, 954, 956, 972, 1258, 955, 957, 973, 958,
     974, 981, 1262, 959]
  , [     975, 1270, 998, 983, 1372, 986, 988, 1274, 1002, 987, 989, 1010,
     990, 1005, 1278, 1006, 991, 1391, 1014, 1007, 1399, 1437, 1015, 1404,
     1018, 1020, 1403, 1405, 1019, 1021, 1455, 1022, 2267, 1407, 1479, 1023,
     1468, 1484, 2286, 1467, 1469, 1485, 1470, 1486, 1493, 2295, 1471, 1487,
     1541, 1510, 1495, 2299, 1498, 1500, 1543, 1514, 1499, 1501, 1522, 1502,
     1517, 1549, 1518, 1503]
  , [     1557, 1526, 1519, 1551, 2501, 1527, 1559, 1530, 1532, 1564, 2503, 1531,
     1533, 1565, 1534, 1566, 1581, 2509, 1535, 1567, 1605, 1590, 1583, 2511,
     2565, 1591, 1607, 1594, 1596, 1612, 2567, 1595, 1597, 1613, 1598, 1614,
     1621, 1792, 1599, 1615, 2581, 1638, 1623, 1794, 1626, 1628, 1677, 1642,
     1627, 1629, 1650, 1630, 1645, 1808, 1646, 1631, 1802, 1654, 1647, 1810,
     1706, 1655, 1693, 1658]
  , [     1660, 1709, 1814, 1659, 1661, 1733, 1662, 1711, 1818, 1820, 1663, 1735,
     1722, 1724, 1740, 1822, 1723, 1725, 1741, 1726, 1742, 1749, 1839, 1727,
     1743, 1847, 1766, 1751, 1852, 1754, 1756, 1851, 1770, 1755, 1757, 1778,
     1758, 1773, 1855, 1774, 1759, 1894, 1782, 1775, 1882, 1884, 1783, 1898,
     1786, 1788, 1906, 1886, 1787, 1789, 1902, 1790, 2747, 1910, 1903, 1791,
     1962, 1911, 1949, 1914]
  , [     1916, 1965, 2790, 1915, 1917, 1989, 1918, 1967, 2794, 2779, 1919, 1991,
     1978, 1980, 1996, 2798, 1979, 1981, 1997, 1982, 1998, 2005, 2807, 1983,
     1999, 2812, 2022, 2007, 2811, 2010, 2012, 2814, 2026, 2011, 2013, 2034,
     2014, 2029, 2973, 2030, 2015, 2989, 2038, 2031, 2941, 3013, 2039, 2991,
     2042, 2044, 2943, 3015, 2043, 2045, 3020, 2046, 3003, 3005, 3021, 2047,
     3022, 3029, 3310, 3007]
  , [     3023, 3318, 3046, 3031, 3420, 3034, 3036, 3322, 3050, 3035, 3037, 3058,
     3038, 3053, 3326, 3054, 3039, 3439, 3062, 3055, 3447, 3485, 3063, 3452,
     3066, 3068, 3451, 3453, 3067, 3069, 3503, 3070]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 416,
    maskSum lsU (getMask i) = i + 220 := by decide

theorem M_ok : ∀ i ∈ Finset.range 416,
    maskSum lsU (getMask i) = i + 220 := by
  intro i hi
  have hi' : i < 416 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 220 ≤ n → n ≤ 635 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 220), ?_⟩
  have h := M_ok (n - 220) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 220 ≤ n → n + 220 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 220 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 220 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (220 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4671319
