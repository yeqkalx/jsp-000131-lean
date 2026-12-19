import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `357` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·192 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791421

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 192

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (7, 3), (21, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (3, 8),
   (9, 4), (21, 3), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (21, 4),
   (3, 12), (9, 6), (14, 5), (7, 7), (3, 13),
   (21, 5), (3, 14), (9, 7), (7, 8), (14, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 548 + 192 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     477, 447, 486, 497, 478, 487, 836, 479, 817, 500, 499, 494,
     501, 838, 495, 819, 502, 821, 508, 503, 852, 509, 846, 828,
     823, 510, 829, 854, 511, 860, 830, 901, 861, 831, 870, 881,
     862, 871, 903, 863, 909, 884, 883, 878, 885, 917, 879, 911,
     886, 918, 892, 887, 919, 893, 925, 964, 934, 894, 926, 935,
     895, 927, 966, 948]
  , [     947, 942, 949, 973, 943, 980, 950, 974, 956, 951, 975, 957,
     982, 995, 988, 958, 1135, 989, 959, 998, 1009, 990, 999, 1149,
     991, 1220, 1012, 1011, 1006, 1013, 1151, 1007, 1222, 1014, 1203, 1020,
     1015, 1229, 1021, 1236, 1206, 1230, 1022, 1207, 1231, 1023, 1238, 1251,
     1244, 1214, 2111, 1245, 1215, 1254, 1265, 1246, 1255, 1348, 1247, 1329,
     1268, 1267, 1262, 1269]
  , [     1350, 1263, 1331, 1270, 1333, 1276, 1271, 1364, 1277, 1358, 1340, 1335,
     1278, 1341, 1366, 1279, 1372, 1342, 1413, 1373, 1343, 1382, 1393, 1374,
     1383, 1415, 1375, 1421, 1396, 1395, 1390, 1397, 1429, 1391, 1423, 1398,
     1430, 1404, 1399, 1431, 1405, 1437, 1476, 1446, 1406, 1438, 1447, 1407,
     1439, 1478, 1460, 1459, 1454, 1461, 1485, 1455, 1492, 1462, 1486, 1468,
     1463, 1487, 1469, 1494]
  , [     1507, 1500, 1470, 2367, 1501, 1471, 1510, 1521, 1502, 1511, 1860, 1503,
     1841, 1524, 1523, 1518, 1525, 1862, 1519, 1843, 1526, 1845, 1532, 1527,
     1876, 1533, 1870, 1852, 1847, 1534, 1853, 1878, 1535, 1884, 1854, 1925,
     1885, 1855, 1894, 1905, 1886, 1895, 1927, 1887, 1933, 1908, 1907, 1902,
     1909, 1941, 1903, 1935, 1910, 1942, 1916, 1911, 1943, 1917, 1949, 1988,
     1958, 1918, 1950, 1959]
  , [     1919, 1951, 1990, 1972, 1971, 1966, 1973, 1997, 1967, 2004, 1974, 1998,
     1980, 1975, 1999, 1981, 2006, 2019, 2012, 1982, 2879, 2013, 1983, 2022,
     2033, 2014, 2023, 2957, 2015, 2931, 2036, 2035, 2030, 2037, 2959, 2031,
     2966, 2038, 2935, 2044, 2039, 2973, 2045, 2982, 2942, 2974, 2046, 2943,
     2975, 2047, 2996, 2995, 2990, 2997, 3021, 2991, 3028, 2998, 3022, 3004,
     2999, 3023, 3005, 3030]
  , [     3043, 3036, 3006, 3183, 3037, 3007, 3046, 3057, 3038, 3047, 3197, 3039,
     3268, 3060, 3059, 3054, 3061, 3199, 3055, 3270, 3062, 3251, 3068, 3063,
     3277, 3069, 3284, 3254, 3278, 3070, 3255, 3279, 3071, 3286, 3299, 3292,
     3262]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 357,
    maskSum lsU (getMask i) = i + 192 := by decide

theorem M_ok : ∀ i ∈ Finset.range 357,
    maskSum lsU (getMask i) = i + 192 := by
  intro i hi
  have hi' : i < 357 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 192 ≤ n → n ≤ 548 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 192), ?_⟩
  have h := M_ok (n - 192) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 192 ≤ n → n + 192 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 192 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 192 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (192 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791421
