import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 16, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 16, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·218 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111619

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 16, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 218

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (16, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (16, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (16, 2), (19, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (8, 4), (16, 3), (3, 8),
   (19, 3), (11, 4), (3, 9), (8, 5), (3, 10),
   (16, 4), (19, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (16, 5), (3, 13), (11, 6), (8, 7),
   (19, 5), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 640 + 218 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     499, 479, 666, 505, 495, 667, 502, 781, 506, 503, 690, 507,
     509, 691, 671, 783, 697, 510, 722, 694, 511, 698, 695, 797,
     699, 701, 813, 726, 798, 730, 702, 799, 731, 703, 815, 747,
     749, 754, 734, 823, 755, 735, 829, 761, 751, 1031, 758, 830,
     762, 759, 831, 763, 765, 877, 882, 862, 898, 766, 863, 899,
     767, 879, 905, 886]
  , [     912, 890, 887, 906, 891, 893, 907, 909, 914, 916, 894, 915,
     910, 895, 921, 911, 1079, 918, 1083, 922, 919, 1110, 923, 925,
     1086, 939, 941, 946, 926, 1131, 947, 927, 1118, 953, 943, 978,
     950, 1145, 954, 951, 1142, 955, 957, 1143, 982, 1147, 986, 958,
     1165, 987, 959, 1150, 1003, 1005, 1010, 990, 1167, 1011, 991, 1286,
     1017, 1007, 1287, 1014]
  , [     1181, 1018, 1015, 1197, 1019, 1021, 1294, 1203, 1183, 1295, 1022, 1199,
     1234, 1023, 1303, 1210, 1207, 1309, 1211, 1213, 1325, 1238, 1310, 1242,
     1214, 1311, 1243, 1215, 1327, 1259, 1261, 1266, 1246, 1335, 1267, 1247,
     1341, 1273, 1263, 2267, 1270, 1342, 1274, 1271, 1343, 1275, 1277, 1389,
     1394, 1374, 1410, 1278, 1375, 1411, 1279, 1391, 1417, 1398, 1424, 1402,
     1399, 1418, 1403, 1405]
  , [     1419, 1421, 1426, 1428, 1406, 1427, 1422, 1407, 1433, 1423, 2442, 1430,
     1597, 1434, 1431, 2450, 1435, 1437, 1664, 1451, 1453, 1458, 1438, 1645,
     1459, 1439, 1666, 1465, 1455, 1490, 1462, 1647, 1466, 1463, 1680, 1467,
     1469, 1674, 1494, 1661, 1498, 1470, 1682, 1499, 1471, 1683, 1515, 1517,
     1522, 1502, 2698, 1523, 1503, 1690, 1529, 1519, 1691, 1526, 1805, 1530,
     1527, 1714, 1531, 1533]
  , [     1715, 1695, 1807, 1721, 1534, 1746, 1718, 1535, 1722, 1719, 1821, 1723,
     1725, 1837, 1750, 1822, 1754, 1726, 1823, 1755, 1727, 1839, 1771, 1773,
     1778, 1758, 1847, 1779, 1759, 1853, 1785, 1775, 2779, 1782, 1854, 1786,
     1783, 1855, 1787, 1789, 1901, 1906, 1886, 1922, 1790, 1887, 1923, 1791,
     1903, 1929, 1910, 1936, 1914, 1911, 1930, 1915, 1917, 1931, 1933, 1938,
     1940, 1918, 1939, 1934]
  , [     1919, 1945, 1935, 2954, 1942, 2941, 1946, 1943, 2962, 1947, 1949, 2963,
     1963, 1965, 1970, 1950, 3127, 1971, 1951, 2970, 1977, 1967, 2002, 1974,
     3134, 1978, 1975, 2994, 1979, 1981, 2995, 2006, 3166, 2010, 1982, 3026,
     2011, 1983, 3002, 2027, 2029, 2034, 2014, 3191, 2035, 2015, 3034, 2041,
     2031, 3035, 2038, 3198, 2042, 2039, 3058, 2043, 2045, 3059, 3039, 3334,
     3065, 2046, 3335, 3062]
  , [     2047, 3066, 3063, 3245, 3067, 3069, 3342, 3251, 3231, 3343, 3070, 3247,
     3282, 3071, 3351, 3258, 3255, 3357, 3259, 3261, 3373, 3286, 3358, 3290,
     3262, 3359, 3291, 3263, 3375, 3307, 3309, 3314, 3294, 3383, 3315, 3295,
     3389, 3321, 3311]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 218 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 218 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 218 ≤ n → n ≤ 640 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 218), ?_⟩
  have h := M_ok (n - 218) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 218 ≤ n → n + 218 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 218 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 218 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (218 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111619
