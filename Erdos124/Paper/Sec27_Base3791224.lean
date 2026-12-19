import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `402` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·144 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791224

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 144

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (7, 3), (24, 2), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (24, 3), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (12, 5),
   (24, 4), (3, 12), (9, 6), (7, 7), (3, 13),
   (12, 6), (3, 14), (9, 7), (7, 8), (24, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 545 + 144 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     357, 319, 390, 369, 351, 391, 364, 359, 403, 365, 371, 398,
     373, 366, 399, 1041, 367, 407, 380, 375, 419, 381, 421, 414,
     1045, 382, 415, 772, 383, 423, 773, 429, 435, 785, 437, 430,
     780, 469, 431, 781, 444, 439, 789, 445, 471, 801, 477, 446,
     796, 485, 447, 797, 497, 479, 805, 492, 487, 817, 493, 499,
     812, 501, 494, 813]
  , [     819, 495, 821, 508, 503, 853, 509, 1171, 828, 823, 510, 829,
     855, 511, 861, 830, 1175, 869, 831, 902, 881, 863, 903, 876,
     871, 915, 877, 883, 910, 885, 878, 911, 1297, 879, 919, 892,
     887, 931, 893, 933, 926, 1301, 894, 927, 1313, 895, 935, 1308,
     941, 947, 1309, 949, 942, 1317, 981, 943, 1329, 956, 951, 1324,
     957, 983, 1325, 989]
  , [     958, 1333, 997, 959, 1365, 1009, 991, 1340, 1004, 999, 1341, 1005,
     1011, 1373, 1013, 1006, 1381, 1343, 1007, 1393, 1020, 1015, 1388, 1021,
     1427, 1389, 1395, 1022, 1397, 1390, 1023, 2141, 1391, 1431, 1404, 1399,
     1443, 1405, 1445, 1438, 2156, 1406, 1439, 1796, 1407, 1447, 1797, 1453,
     1459, 1809, 1461, 1454, 1804, 1493, 1455, 1805, 1468, 1463, 1813, 1469,
     1495, 1825, 1501, 1470]
  , [     1820, 1509, 1471, 1821, 1521, 1503, 1829, 1516, 1511, 1841, 1517, 1523,
     1836, 1525, 1518, 1837, 1843, 1519, 1845, 1532, 1527, 1877, 1533, 2271,
     1852, 1847, 1534, 1853, 1879, 1535, 1885, 1854, 2286, 1893, 1855, 1926,
     1905, 1887, 1927, 1900, 1895, 1939, 1901, 1907, 1934, 1909, 1902, 1935,
     2397, 1903, 1943, 1916, 1911, 1955, 1917, 1957, 1950, 2412, 1918, 1951,
     2413, 1919, 1959, 2421]
  , [     1965, 1971, 3089, 1973, 1966, 2428, 2005, 1967, 2429, 1980, 1975, 3093,
     1981, 2007, 2820, 2013, 1982, 2821, 2021, 1983, 2833, 2033, 2015, 2828,
     2028, 2023, 2829, 2029, 2035, 2837, 2037, 2030, 2849, 2525, 2031, 2844,
     2044, 2039, 2845, 2045, 2527, 2853, 2540, 2046, 2865, 2541, 2047, 2860,
     2549, 2542, 2861, 2867, 2543, 2869, 2556, 2551, 2901, 2557, 3219, 2876,
     2871, 2558, 2877, 2903]
  , [     2559, 2909, 2878, 3223, 2917, 2879, 2950, 2929, 2911, 2951, 2924, 2919,
     2963, 2925, 2931, 2958, 2933, 2926, 2959, 3345, 2927, 2967, 2940, 2935,
     2979, 2941, 2981, 2974, 3349, 2942, 2975, 3361, 2943, 2983, 3356, 2989,
     2995, 3357, 2997, 2990, 3365, 3029, 2991, 3377, 3004, 2999, 3372, 3005,
     3031, 3373, 3037, 3006, 3381, 3045, 3007, 3413, 3057, 3039, 3388, 3052,
     3047, 3389, 3053, 3059]
  , [     3421, 3061, 3054, 3429, 3391, 3055, 3441, 3068, 3063, 3436, 3069, 3475,
     3437, 3443, 3070, 3445, 3438, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 402,
    maskSum lsU (getMask i) = i + 144 := by decide

theorem M_ok : ∀ i ∈ Finset.range 402,
    maskSum lsU (getMask i) = i + 144 := by
  intro i hi
  have hi' : i < 402 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 144 ≤ n → n ≤ 545 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 144), ?_⟩
  have h := M_ok (n - 144) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 144 ≤ n → n + 144 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 144 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 144 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (144 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791224
