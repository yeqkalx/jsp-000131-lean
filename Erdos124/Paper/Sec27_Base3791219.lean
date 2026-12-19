import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `383` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·151 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791219

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 151

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (7, 3), (19, 2), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (19, 3), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (7, 6), (19, 4), (3, 11),
   (12, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (19, 5), (12, 6), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 533 + 151 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     373, 366, 1028, 405, 367, 418, 380, 375, 419, 381, 407, 768,
     413, 382, 422, 452, 383, 423, 453, 415, 435, 465, 437, 430,
     460, 455, 431, 461, 444, 439, 469, 445, 482, 787, 463, 446,
     476, 471, 447, 477, 497, 486, 791, 478, 487, 817, 479, 499,
     798, 501, 494, 799, 819, 495, 821, 508, 503, 839, 509, 845,
     828, 823, 510, 829]
  , [     866, 511, 847, 830, 860, 855, 831, 861, 881, 870, 1280, 862,
     871, 1190, 863, 883, 1191, 885, 878, 1203, 917, 879, 930, 892,
     887, 931, 893, 919, 1207, 925, 894, 934, 964, 895, 935, 965,
     927, 947, 977, 949, 942, 972, 967, 943, 973, 956, 951, 981,
     957, 994, 1311, 975, 958, 988, 983, 959, 989, 1009, 998, 1340,
     990, 999, 1341, 991]
  , [     1011, 1359, 1013, 1006, 1367, 1343, 1007, 1393, 1020, 1015, 1374, 1021,
     2125, 1375, 1395, 1022, 1397, 1390, 1023, 1429, 1391, 1442, 1404, 1399,
     1443, 1405, 1431, 1792, 1437, 1406, 1446, 1476, 1407, 1447, 1477, 1439,
     1459, 1489, 1461, 1454, 1484, 1479, 1455, 1485, 1468, 1463, 1493, 1469,
     1506, 1811, 1487, 1470, 1500, 1495, 1471, 1501, 1521, 1510, 1815, 1502,
     1511, 1841, 1503, 1523]
  , [     1822, 1525, 1518, 1823, 1843, 1519, 1845, 1532, 1527, 1863, 1533, 1869,
     1852, 1847, 1534, 1853, 1890, 1535, 1871, 1854, 1884, 1879, 1855, 1885,
     1905, 1894, 2295, 1886, 1895, 2381, 1887, 1907, 2302, 1909, 1902, 2303,
     1941, 1903, 1954, 1916, 1911, 1955, 1917, 1943, 3072, 1949, 1918, 1958,
     1988, 1919, 1959, 1989, 1951, 1971, 2001, 1973, 1966, 1996, 1991, 1967,
     1997, 1980, 1975, 2005]
  , [     1981, 2018, 2500, 1999, 1982, 2012, 2007, 1983, 2013, 2033, 2022, 2508,
     2014, 2023, 2509, 2015, 2035, 2517, 2037, 2030, 2835, 2511, 2031, 2524,
     2044, 2039, 2525, 2045, 2534, 2839, 2526, 2046, 2865, 2527, 2047, 2846,
     2549, 2542, 2847, 2867, 2543, 2869, 2556, 2551, 2887, 2557, 2893, 2876,
     2871, 2558, 2877, 2914, 2559, 2895, 2878, 2908, 2903, 2879, 2909, 2929,
     2918, 3328, 2910, 2919]
  , [     3238, 2911, 2931, 3239, 2933, 2926, 3251, 2965, 2927, 2978, 2940, 2935,
     2979, 2941, 2967, 3255, 2973, 2942, 2982, 3012, 2943, 2983, 3013, 2975,
     2995, 3025, 2997, 2990, 3020, 3015, 2991, 3021, 3004, 2999, 3029, 3005,
     3042, 3359, 3023, 3006, 3036, 3031, 3007, 3037, 3057, 3046, 3388, 3038,
     3047, 3389, 3039, 3059, 3407, 3061, 3054, 3415, 3391, 3055, 3441, 3068,
     3063, 3422, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 383,
    maskSum lsU (getMask i) = i + 151 := by decide

theorem M_ok : ∀ i ∈ Finset.range 383,
    maskSum lsU (getMask i) = i + 151 := by
  intro i hi
  have hi' : i < 383 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 151 ≤ n → n ≤ 533 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791219
