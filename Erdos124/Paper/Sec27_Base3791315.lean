import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `375` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·157 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 157

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (15, 2), (3, 5), (7, 3), (3, 6),
   (9, 3), (3, 7), (13, 3), (7, 4), (15, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (13, 4),
   (15, 4), (3, 10), (9, 5), (7, 6), (3, 11),
   (13, 5), (3, 12), (9, 6), (15, 5), (7, 7),
   (3, 13), (3, 14), (9, 7), (13, 6), (7, 8),
   (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 531 + 157 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     381, 399, 406, 449, 382, 407, 428, 383, 434, 429, 436, 414,
     453, 430, 415, 480, 431, 438, 460, 444, 439, 461, 445, 467,
     484, 462, 446, 485, 463, 447, 782, 476, 471, 492, 477, 498,
     493, 500, 478, 797, 494, 479, 820, 495, 502, 814, 508, 503,
     815, 509, 844, 828, 823, 510, 829, 851, 511, 846, 830, 869,
     847, 831, 1107, 860]
  , [     855, 876, 861, 882, 877, 884, 862, 1111, 878, 863, 914, 879,
     886, 915, 892, 887, 1119, 893, 911, 918, 961, 894, 919, 940,
     895, 946, 941, 948, 926, 965, 942, 927, 992, 943, 950, 972,
     956, 951, 973, 957, 979, 996, 974, 958, 997, 975, 959, 1235,
     988, 983, 1004, 989, 1010, 1005, 1012, 990, 1239, 1006, 991, 1266,
     1007, 1014, 1246, 1020]
  , [     1015, 1247, 1021, 1263, 1270, 1326, 1022, 1271, 1327, 1023, 1356, 1340,
     1335, 1278, 1341, 1363, 1279, 1358, 1342, 1381, 1359, 1343, 2220, 1372,
     1367, 1388, 1373, 1394, 1389, 1396, 1374, 2272, 1390, 1375, 1426, 1391,
     1398, 1427, 1404, 1399, 2276, 1405, 1423, 1430, 1473, 1406, 1431, 1452,
     1407, 1458, 1453, 1460, 1438, 1477, 1454, 1439, 1504, 1455, 1462, 1484,
     1468, 1463, 1485, 1469]
  , [     1491, 1508, 1486, 1470, 1509, 1487, 1471, 1806, 1500, 1495, 1516, 1501,
     1522, 1517, 1524, 1502, 1821, 1518, 1503, 1844, 1519, 1526, 1838, 1532,
     1527, 1839, 1533, 1868, 1852, 1847, 1534, 1853, 1875, 1535, 1870, 1854,
     1893, 1871, 1855, 2476, 1884, 1879, 1900, 1885, 1906, 1901, 1908, 1886,
     2528, 1902, 1887, 1938, 1903, 1910, 1939, 1916, 1911, 2532, 1917, 1935,
     1942, 1985, 1918, 1943]
  , [     1964, 1919, 1970, 1965, 1972, 1950, 1989, 1966, 1951, 2016, 1967, 1974,
     1996, 1980, 1975, 1997, 1981, 2003, 2020, 1998, 1982, 2021, 1999, 1983,
     2899, 2012, 2007, 2028, 2013, 2034, 2029, 2036, 2014, 2903, 2030, 2015,
     2930, 2031, 2038, 2910, 2044, 2039, 2911, 2045, 2927, 2934, 2963, 2046,
     2935, 3167, 2047, 2959, 2966, 3009, 2942, 2967, 2988, 2943, 2994, 2989,
     2996, 2974, 3013, 2990]
  , [     2975, 3040, 2991, 2998, 3020, 3004, 2999, 3021, 3005, 3027, 3044, 3022,
     3006, 3045, 3023, 3007, 3283, 3036, 3031, 3052, 3037, 3058, 3053, 3060,
     3038, 3287, 3054, 3039, 3314, 3055, 3062, 3294, 3068, 3063, 3295, 3069,
     3311, 3318, 3374, 3070, 3319, 3375, 3071, 3404, 3388, 3383, 3326, 3389,
     3411, 3327, 3406, 3390, 3429, 3407, 3391]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 375,
    maskSum lsU (getMask i) = i + 157 := by decide

theorem M_ok : ∀ i ∈ Finset.range 375,
    maskSum lsU (getMask i) = i + 157 := by
  intro i hi
  have hi' : i < 375 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 157 ≤ n → n ≤ 531 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 157), ?_⟩
  have h := M_ok (n - 157) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 157 ≤ n → n + 157 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 157 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 157 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (157 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791315
