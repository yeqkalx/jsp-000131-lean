import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 13, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 13, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `399` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·157 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791321

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 13, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 157

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5), (7, 3), (21, 2), (3, 6),
   (9, 3), (3, 7), (13, 3), (7, 4), (3, 8),
   (9, 4), (21, 3), (7, 5), (3, 9), (13, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (21, 4),
   (13, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (21, 5), (3, 14), (9, 7), (13, 6), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 555 + 157 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     367, 374, 406, 380, 375, 407, 381, 413, 769, 452, 382, 414,
     428, 383, 415, 429, 436, 435, 460, 430, 466, 461, 431, 438,
     481, 444, 439, 788, 445, 470, 484, 476, 446, 485, 477, 447,
     796, 486, 478, 492, 487, 479, 493, 500, 499, 807, 494, 813,
     820, 495, 502, 814, 508, 503, 815, 509, 865, 828, 823, 510,
     829, 854, 511, 860]
  , [     830, 869, 861, 831, 1110, 870, 862, 876, 871, 863, 877, 884,
     883, 915, 878, 910, 1119, 879, 886, 918, 892, 887, 919, 893,
     925, 1142, 964, 894, 926, 940, 895, 927, 941, 948, 947, 972,
     942, 978, 973, 943, 950, 993, 956, 951, 1234, 957, 982, 996,
     988, 958, 997, 989, 959, 1238, 998, 990, 1004, 999, 991, 1005,
     1012, 1011, 1246, 1006]
  , [     1255, 1247, 1007, 1014, 1267, 1020, 1015, 1325, 1021, 1263, 1270, 1326,
     1022, 1271, 1327, 1023, 1377, 1340, 1335, 1278, 1341, 1366, 1279, 1372,
     1342, 1381, 1373, 1343, 2164, 1382, 1374, 1388, 1383, 1375, 1389, 1396,
     1395, 1427, 1390, 1422, 2173, 1391, 1398, 1430, 1404, 1399, 1431, 1405,
     1437, 1793, 1476, 1406, 1438, 1452, 1407, 1439, 1453, 1460, 1459, 1484,
     1454, 1490, 1485, 1455]
  , [     1462, 1505, 1468, 1463, 1812, 1469, 1494, 1508, 1500, 1470, 1509, 1501,
     1471, 1820, 1510, 1502, 1516, 1511, 1503, 1517, 1524, 1523, 1831, 1518,
     1837, 1844, 1519, 1526, 1838, 1532, 1527, 1839, 1533, 1889, 1852, 1847,
     1534, 1853, 1878, 1535, 1884, 1854, 1893, 1885, 1855, 2420, 1894, 1886,
     1900, 1895, 1887, 1901, 1908, 1907, 1939, 1902, 1934, 2429, 1903, 1910,
     1942, 1916, 1911, 1943]
  , [     1917, 1949, 2477, 1988, 1918, 1950, 1964, 1919, 1951, 1965, 1972, 1971,
     1996, 1966, 2002, 1997, 1967, 1974, 2017, 1980, 1975, 2525, 1981, 2006,
     2020, 2012, 1982, 2021, 2013, 1983, 2548, 2022, 2014, 2028, 2023, 2015,
     2029, 2036, 2035, 2556, 2030, 2863, 2557, 2031, 2038, 2871, 2044, 2039,
     2902, 2045, 2908, 2878, 2917, 2046, 2879, 3158, 2047, 2910, 2924, 2919,
     2911, 2925, 2932, 2931]
  , [     2963, 2926, 2958, 3167, 2927, 2934, 2966, 2940, 2935, 2967, 2941, 2973,
     3190, 3012, 2942, 2974, 2988, 2943, 2975, 2989, 2996, 2995, 3020, 2990,
     3026, 3021, 2991, 2998, 3041, 3004, 2999, 3282, 3005, 3030, 3044, 3036,
     3006, 3045, 3037, 3007, 3286, 3046, 3038, 3052, 3047, 3039, 3053, 3060,
     3059, 3294, 3054, 3303, 3295, 3055, 3062, 3315, 3068, 3063, 3373, 3069,
     3311, 3318, 3374, 3070]
  , [     3319, 3375, 3071, 3425, 3388, 3383, 3326, 3389, 3414, 3327, 3420, 3390,
     3429, 3421, 3391]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 399,
    maskSum lsU (getMask i) = i + 157 := by decide

theorem M_ok : ∀ i ∈ Finset.range 399,
    maskSum lsU (getMask i) = i + 157 := by
  intro i hi
  have hi' : i < 399 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 157 ≤ n → n ≤ 555 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791321
