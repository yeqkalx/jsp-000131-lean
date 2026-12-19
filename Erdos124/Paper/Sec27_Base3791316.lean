import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `380` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·164 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 164

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (13, 3), (7, 4), (16, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (13, 4),
   (3, 10), (9, 5), (16, 4), (7, 6), (3, 11),
   (13, 5), (3, 12), (9, 6), (7, 7), (16, 5),
   (3, 13), (3, 14), (9, 7), (13, 6), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 543 + 164 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     413, 383, 434, 429, 414, 435, 464, 415, 771, 454, 431, 438,
     455, 444, 439, 468, 445, 775, 462, 483, 446, 463, 470, 447,
     476, 471, 783, 477, 487, 498, 493, 478, 499, 807, 479, 813,
     798, 495, 502, 799, 508, 503, 815, 509, 839, 828, 823, 510,
     829, 1071, 511, 867, 830, 847, 854, 831, 860, 855, 1123, 861,
     871, 882, 877, 862]
  , [     883, 908, 863, 914, 909, 879, 886, 1139, 892, 887, 960, 893,
     918, 961, 924, 894, 1143, 925, 895, 946, 941, 926, 947, 976,
     927, 1151, 966, 943, 950, 967, 956, 951, 980, 957, 1199, 974,
     995, 958, 975, 982, 959, 988, 983, 1251, 989, 999, 1010, 1005,
     990, 1011, 1295, 991, 1255, 1266, 1007, 1014, 1267, 1020, 1015, 1325,
     1021, 1263, 1270, 1311]
  , [     1022, 1271, 1327, 1023, 1351, 1340, 1335, 1278, 1341, 2140, 1279, 1379,
     1342, 1359, 1366, 1343, 1372, 1367, 2188, 1373, 1383, 1394, 1389, 1374,
     1395, 1420, 1375, 1426, 1421, 1391, 1398, 2204, 1404, 1399, 1472, 1405,
     1430, 1473, 1436, 1406, 2256, 1437, 1407, 1458, 1453, 1438, 1459, 1488,
     1439, 1795, 1478, 1455, 1462, 1479, 1468, 1463, 1492, 1469, 1799, 1486,
     1507, 1470, 1487, 1494]
  , [     1471, 1500, 1495, 1807, 1501, 1511, 1522, 1517, 1502, 1523, 1831, 1503,
     1837, 1822, 1519, 1526, 1823, 1532, 1527, 1839, 1533, 1863, 1852, 1847,
     1534, 1853, 2396, 1535, 1891, 1854, 1871, 1878, 1855, 1884, 1879, 2444,
     1885, 1895, 1906, 1901, 1886, 1907, 1932, 1887, 1938, 1933, 1903, 1910,
     2460, 1916, 1911, 1984, 1917, 1942, 1985, 1948, 1918, 2512, 1949, 1919,
     1970, 1965, 1950, 1971]
  , [     2000, 1951, 2516, 1990, 1967, 1974, 1991, 1980, 1975, 2004, 1981, 2524,
     1998, 2019, 1982, 1999, 2006, 1983, 2012, 2007, 2855, 2013, 2023, 2034,
     2029, 2014, 2035, 2556, 2015, 2863, 2557, 2031, 2038, 2871, 2044, 2039,
     3119, 2045, 2915, 2878, 2895, 2046, 2879, 2908, 2047, 3171, 2909, 2919,
     2930, 2925, 2910, 2931, 2956, 2911, 2962, 2957, 2927, 2934, 3187, 2940,
     2935, 3008, 2941, 2966]
  , [     3009, 2972, 2942, 3191, 2973, 2943, 2994, 2989, 2974, 2995, 3024, 2975,
     3199, 3014, 2991, 2998, 3015, 3004, 2999, 3028, 3005, 3247, 3022, 3043,
     3006, 3023, 3030, 3007, 3036, 3031, 3299, 3037, 3047, 3058, 3053, 3038,
     3059, 3343, 3039, 3303, 3314, 3055, 3062, 3315, 3068, 3063, 3373, 3069,
     3311, 3318, 3359, 3070, 3319, 3375, 3071, 3399, 3388, 3383, 3326, 3389]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 380,
    maskSum lsU (getMask i) = i + 164 := by decide

theorem M_ok : ∀ i ∈ Finset.range 380,
    maskSum lsU (getMask i) = i + 164 := by
  intro i hi
  have hi' : i < 380 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 164 ≤ n → n ≤ 543 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 164), ?_⟩
  have h := M_ok (n - 164) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 164 ≤ n → n + 164 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 164 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 164 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (164 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791316
