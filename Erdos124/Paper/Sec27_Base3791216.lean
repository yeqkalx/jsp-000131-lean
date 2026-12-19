import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `380` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·151 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791216

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 151

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (16, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (16, 4), (7, 6), (3, 11),
   (12, 5), (3, 12), (9, 6), (7, 7), (16, 5),
   (3, 13), (12, 6), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 530 + 151 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     397, 367, 418, 380, 375, 419, 381, 399, 1041, 412, 382, 422,
     413, 383, 423, 452, 414, 435, 453, 415, 430, 465, 454, 431,
     460, 444, 439, 461, 445, 482, 469, 462, 446, 787, 463, 447,
     476, 471, 486, 477, 492, 487, 791, 478, 499, 812, 479, 494,
     798, 819, 495, 799, 508, 503, 838, 509, 844, 828, 823, 510,
     829, 866, 511, 846]
  , [     830, 1186, 847, 831, 860, 855, 870, 861, 876, 871, 1190, 862,
     883, 1191, 863, 878, 1203, 909, 879, 930, 892, 887, 931, 893,
     911, 1207, 924, 894, 934, 925, 895, 935, 964, 926, 947, 965,
     927, 942, 977, 966, 943, 972, 956, 951, 973, 957, 994, 981,
     974, 958, 1311, 975, 959, 988, 983, 998, 989, 1004, 999, 1341,
     990, 1011, 1358, 991]
  , [     1006, 1359, 1343, 1007, 1367, 1020, 1015, 1388, 1021, 2124, 1374, 1395,
     1022, 1375, 1390, 1023, 1421, 1391, 1442, 1404, 1399, 1443, 1405, 1423,
     2141, 1436, 1406, 1446, 1437, 1407, 1447, 1476, 1438, 1459, 1477, 1439,
     1454, 1489, 1478, 1455, 1484, 1468, 1463, 1485, 1469, 1506, 1493, 1486,
     1470, 1811, 1487, 1471, 1500, 1495, 1510, 1501, 1516, 1511, 1815, 1502,
     1523, 1836, 1503, 1518]
  , [     1822, 1843, 1519, 1823, 1532, 1527, 1862, 1533, 1868, 1852, 1847, 1534,
     1853, 1890, 1535, 1870, 1854, 2286, 1871, 1855, 1884, 1879, 1894, 1885,
     1900, 1895, 2380, 1886, 1907, 2302, 1887, 1902, 2303, 1933, 1903, 1954,
     1916, 1911, 1955, 1917, 1935, 2397, 1948, 1918, 1958, 1949, 1919, 1959,
     1988, 1950, 1971, 1989, 1951, 1966, 2001, 1990, 1967, 1996, 1980, 1975,
     1997, 1981, 2018, 2005]
  , [     1998, 1982, 2500, 1999, 1983, 2012, 2007, 2022, 2013, 2028, 2023, 2508,
     2014, 2035, 2509, 2015, 2030, 2517, 2510, 2031, 2835, 2044, 2039, 2524,
     2045, 2534, 2525, 2540, 2046, 2839, 2526, 2047, 2860, 2527, 2542, 2846,
     2867, 2543, 2847, 2556, 2551, 2886, 2557, 2892, 2876, 2871, 2558, 2877,
     2914, 2559, 2894, 2878, 3234, 2895, 2879, 2908, 2903, 2918, 2909, 2924,
     2919, 3238, 2910, 2931]
  , [     3239, 2911, 2926, 3251, 2957, 2927, 2978, 2940, 2935, 2979, 2941, 2959,
     3255, 2972, 2942, 2982, 2973, 2943, 2983, 3012, 2974, 2995, 3013, 2975,
     2990, 3025, 3014, 2991, 3020, 3004, 2999, 3021, 3005, 3042, 3029, 3022,
     3006, 3359, 3023, 3007, 3036, 3031, 3046, 3037, 3052, 3047, 3389, 3038,
     3059, 3406, 3039, 3054, 3407, 3391, 3055, 3415, 3068, 3063, 3436, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 380,
    maskSum lsU (getMask i) = i + 151 := by decide

theorem M_ok : ∀ i ∈ Finset.range 380,
    maskSum lsU (getMask i) = i + 151 := by
  intro i hi
  have hi' : i < 380 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 151 ≤ n → n ≤ 530 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 151), ?_⟩
  have h := M_ok (n - 151) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 151 ≤ n → n + 151 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 151 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 151 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (151 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791216
