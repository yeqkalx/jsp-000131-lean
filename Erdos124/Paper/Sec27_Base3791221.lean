import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `399` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·144 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791221

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 144

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (21, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (7, 3), (21, 2), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (21, 3), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (21, 4),
   (12, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (12, 6), (21, 5), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 542 + 144 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     369, 350, 390, 364, 351, 391, 365, 371, 403, 373, 366, 398,
     1029, 367, 399, 380, 375, 407, 381, 413, 450, 769, 382, 414,
     1045, 383, 415, 772, 429, 435, 773, 437, 430, 785, 461, 431,
     780, 444, 439, 781, 445, 463, 789, 476, 446, 832, 477, 447,
     796, 497, 478, 797, 492, 479, 817, 493, 499, 812, 501, 494,
     813, 819, 495, 821]
  , [     508, 503, 845, 509, 1159, 828, 823, 510, 829, 847, 511, 860,
     830, 899, 861, 831, 1175, 881, 862, 902, 876, 863, 903, 877,
     883, 915, 885, 878, 910, 1285, 879, 911, 892, 887, 919, 893,
     925, 962, 1293, 894, 926, 1301, 895, 927, 1344, 941, 947, 1308,
     949, 942, 1309, 973, 943, 1329, 956, 951, 1324, 957, 975, 1325,
     988, 958, 1333, 989]
  , [     959, 1357, 1009, 990, 1340, 1004, 991, 1341, 1005, 1011, 1372, 1013,
     1006, 1373, 1343, 1007, 1393, 1020, 1015, 1388, 1021, 1415, 1389, 1395,
     1022, 1397, 1390, 1023, 2140, 1391, 1423, 1404, 1399, 1431, 1405, 1437,
     1474, 1793, 1406, 1438, 2157, 1407, 1439, 1796, 1453, 1459, 1797, 1461,
     1454, 1809, 1485, 1455, 1804, 1468, 1463, 1805, 1469, 1487, 1813, 1500,
     1470, 1856, 1501, 1471]
  , [     1820, 1521, 1502, 1821, 1516, 1503, 1841, 1517, 1523, 1836, 1525, 1518,
     1837, 1843, 1519, 1845, 1532, 1527, 1869, 1533, 2270, 1852, 1847, 1534,
     1853, 1871, 1535, 1884, 1854, 1923, 1885, 1855, 2287, 1905, 1886, 1926,
     1900, 1887, 1927, 1901, 1907, 1939, 1909, 1902, 1934, 2396, 1903, 1935,
     1916, 1911, 1943, 1917, 1949, 1986, 2412, 1918, 1950, 2413, 1919, 1951,
     2421, 1965, 1971, 3077]
  , [     1973, 1966, 2428, 1997, 1967, 2429, 1980, 1975, 2817, 1981, 1999, 3093,
     2012, 1982, 2820, 2013, 1983, 2821, 2033, 2014, 2833, 2028, 2015, 2828,
     2029, 2035, 2829, 2037, 2030, 2837, 2524, 2031, 2880, 2044, 2039, 2844,
     2045, 2526, 2845, 2540, 2046, 2865, 2541, 2047, 2860, 2549, 2542, 2861,
     2867, 2543, 2869, 2556, 2551, 2893, 2557, 3207, 2876, 2871, 2558, 2877,
     2895, 2559, 2908, 2878]
  , [     2947, 2909, 2879, 3223, 2929, 2910, 2950, 2924, 2911, 2951, 2925, 2931,
     2963, 2933, 2926, 2958, 3333, 2927, 2959, 2940, 2935, 2967, 2941, 2973,
     3010, 3341, 2942, 2974, 3349, 2943, 2975, 3392, 2989, 2995, 3356, 2997,
     2990, 3357, 3021, 2991, 3377, 3004, 2999, 3372, 3005, 3023, 3373, 3036,
     3006, 3381, 3037, 3007, 3405, 3057, 3038, 3388, 3052, 3039, 3389, 3053,
     3059, 3420, 3061, 3054]
  , [     3421, 3391, 3055, 3441, 3068, 3063, 3436, 3069, 3463, 3437, 3443, 3070,
     3445, 3438, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 399,
    maskSum lsU (getMask i) = i + 144 := by decide

theorem M_ok : ∀ i ∈ Finset.range 399,
    maskSum lsU (getMask i) = i + 144 := by
  intro i hi
  have hi' : i < 399 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 144 ≤ n → n ≤ 542 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791221
