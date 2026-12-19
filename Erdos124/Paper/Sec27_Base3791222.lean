import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `386` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·151 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791222

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 151

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (22, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (22, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (7, 3), (22, 2), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (22, 3), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (22, 4),
   (12, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (12, 6), (3, 14), (9, 7), (22, 5), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 536 + 151 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     365, 371, 1028, 373, 366, 1029, 448, 367, 418, 380, 375, 419,
     381, 421, 769, 452, 382, 422, 453, 383, 423, 465, 429, 435,
     460, 437, 430, 461, 467, 431, 469, 444, 439, 787, 445, 482,
     476, 471, 446, 477, 485, 447, 791, 478, 486, 805, 479, 487,
     798, 493, 499, 799, 501, 494, 813, 819, 495, 821, 508, 503,
     851, 509, 853, 828]
  , [     823, 510, 829, 866, 511, 855, 830, 861, 869, 831, 1187, 862,
     870, 1281, 863, 871, 1190, 877, 883, 1191, 885, 878, 1203, 960,
     879, 930, 892, 887, 931, 893, 933, 1207, 964, 894, 934, 965,
     895, 935, 977, 941, 947, 972, 949, 942, 973, 979, 943, 981,
     956, 951, 1311, 957, 994, 988, 983, 958, 989, 997, 959, 1363,
     990, 998, 1340, 991]
  , [     999, 1341, 1005, 1011, 1367, 1013, 1006, 1381, 1343, 1007, 1374, 1020,
     1015, 1375, 1021, 2133, 1389, 1395, 1022, 1397, 1390, 1023, 1472, 1391,
     1442, 1404, 1399, 1443, 1405, 1445, 1793, 1476, 1406, 1446, 1477, 1407,
     1447, 1489, 1453, 1459, 1484, 1461, 1454, 1485, 1491, 1455, 1493, 1468,
     1463, 1811, 1469, 1506, 1500, 1495, 1470, 1501, 1509, 1471, 1815, 1502,
     1510, 1829, 1503, 1511]
  , [     1822, 1517, 1523, 1823, 1525, 1518, 1837, 1843, 1519, 1845, 1532, 1527,
     1875, 1533, 1877, 1852, 1847, 1534, 1853, 1890, 1535, 1879, 1854, 1885,
     1893, 1855, 2287, 1886, 1894, 2295, 1887, 1895, 2389, 1901, 1907, 2302,
     1909, 1902, 2303, 1984, 1903, 1954, 1916, 1911, 1955, 1917, 1957, 3073,
     1988, 1918, 1958, 1989, 1919, 1959, 2001, 1965, 1971, 1996, 1973, 1966,
     1997, 2003, 1967, 2005]
  , [     1980, 1975, 2500, 1981, 2018, 2012, 2007, 1982, 2013, 2021, 1983, 2508,
     2014, 2022, 2509, 2015, 2023, 2517, 2029, 2035, 2835, 2037, 2030, 2524,
     2519, 2031, 2525, 2044, 2039, 2839, 2045, 2534, 2853, 2527, 2046, 2846,
     2541, 2047, 2847, 2549, 2542, 2861, 2867, 2543, 2869, 2556, 2551, 2899,
     2557, 2901, 2876, 2871, 2558, 2877, 2914, 2559, 2903, 2878, 2909, 2917,
     2879, 3235, 2910, 2918]
  , [     3329, 2911, 2919, 3238, 2925, 2931, 3239, 2933, 2926, 3251, 3008, 2927,
     2978, 2940, 2935, 2979, 2941, 2981, 3255, 3012, 2942, 2982, 3013, 2943,
     2983, 3025, 2989, 2995, 3020, 2997, 2990, 3021, 3027, 2991, 3029, 3004,
     2999, 3359, 3005, 3042, 3036, 3031, 3006, 3037, 3045, 3007, 3411, 3038,
     3046, 3388, 3039, 3047, 3389, 3053, 3059, 3415, 3061, 3054, 3429, 3391,
     3055, 3422, 3068, 3063]
  , [     3423, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 386,
    maskSum lsU (getMask i) = i + 151 := by decide

theorem M_ok : ∀ i ∈ Finset.range 386,
    maskSum lsU (getMask i) = i + 151 := by
  intro i hi
  have hi' : i < 386 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 151 ≤ n → n ≤ 536 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791222
