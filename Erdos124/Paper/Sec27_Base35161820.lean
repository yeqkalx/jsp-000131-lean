import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 16, 18, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 16, 18, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `353` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·238 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35161820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 16, 18, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 238

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (16, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (16, 1), (18, 1),
   (20, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (3, 5), (16, 2), (18, 2), (20, 2), (5, 4),
   (3, 6), (3, 7), (5, 5), (16, 3), (18, 3),
   (3, 8), (20, 3), (5, 6), (3, 9), (3, 10),
   (16, 4), (5, 7), (18, 4), (20, 4), (3, 11),
   (5, 8), (3, 12), (16, 5), (3, 13), (18, 5),
   (5, 9), (20, 5), (3, 14), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 590 + 238 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     790, 763, 764, 791, 808, 765, 816, 766, 1025, 810, 767, 796,
     811, 812, 797, 820, 798, 843, 814, 799, 822, 815, 824, 823,
     932, 825, 847, 826, 855, 872, 827, 828, 858, 944, 829, 859,
     830, 875, 876, 831, 884, 862, 948, 878, 863, 886, 879, 888,
     887, 952, 889, 1053, 890, 975, 954, 891, 892, 955, 956, 893,
     1079, 894, 987, 958]
  , [     895, 1004, 959, 1012, 990, 1114, 1006, 991, 1014, 1007, 1016, 1015,
     1087, 1017, 1118, 1018, 1134, 1119, 1019, 1020, 1144, 1143, 1021, 1145,
     1022, 1146, 1231, 1023, 1147, 1148, 1211, 1212, 1149, 2168, 1150, 1243,
     1214, 1151, 1260, 1215, 1268, 1246, 1312, 1262, 1247, 1270, 1263, 1272,
     1271, 1300, 1273, 1316, 1274, 2292, 1302, 1275, 1276, 1303, 1320, 1277,
     1328, 1278, 2324, 1322]
  , [     1279, 1308, 1323, 1324, 1309, 1332, 1310, 1355, 1326, 1311, 1334, 1327,
     1336, 1335, 1444, 1337, 1359, 1338, 1367, 1384, 1339, 1340, 1370, 1456,
     1341, 1371, 1342, 1387, 1388, 1343, 1396, 1374, 1460, 1390, 1375, 1398,
     1391, 1400, 1399, 1464, 1401, 1562, 1402, 1487, 1466, 1403, 1404, 1467,
     1468, 1405, 1566, 1406, 1499, 1470, 1407, 1516, 1471, 1524, 1502, 1593,
     1518, 1503, 1526, 1519]
  , [     1528, 1527, 1626, 1529, 1597, 1530, 1598, 1643, 1531, 1532, 1652, 1630,
     1533, 1646, 1534, 1654, 1647, 1535, 1655, 1720, 1657, 2555, 1658, 1743,
     1722, 1659, 1660, 1723, 1724, 1661, 2559, 1662, 1755, 1726, 1663, 1772,
     1727, 1780, 1758, 1824, 1774, 1759, 1782, 1775, 1784, 1783, 1812, 1785,
     1828, 1786, 2804, 1814, 1787, 1788, 1815, 1832, 1789, 1840, 1790, 2836,
     1834, 1791, 1820, 1835]
  , [     1836, 1821, 1844, 1822, 1867, 1838, 1823, 1846, 1839, 1848, 1847, 1956,
     1849, 1871, 1850, 1879, 1896, 1851, 1852, 1882, 1968, 1853, 1883, 1854,
     1899, 1900, 1855, 1908, 1886, 1972, 1902, 1887, 1910, 1903, 1912, 1911,
     1976, 1913, 2924, 1914, 1999, 1978, 1915, 1916, 1979, 1980, 1917, 2936,
     1918, 2011, 1982, 1919, 2028, 1983, 2036, 2014, 2940, 2030, 2015, 2038,
     2031, 2040, 2039, 3006]
  , [     2041, 3052, 2042, 3060, 3038, 2043, 2044, 3039, 3062, 2045, 3064, 2046,
     3135, 3065, 2047, 3066, 3182, 3167, 3067, 3068, 3192, 3191, 3069, 3193,
     3070, 3194, 3279, 3071, 3195, 3196, 3259, 3260, 3197]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 353,
    maskSum lsU (getMask i) = i + 238 := by decide

theorem M_ok : ∀ i ∈ Finset.range 353,
    maskSum lsU (getMask i) = i + 238 := by
  intro i hi
  have hi' : i < 353 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 238 ≤ n → n ≤ 590 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 238), ?_⟩
  have h := M_ok (n - 238) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 238 ≤ n → n + 238 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 238 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 238 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (238 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35161820
