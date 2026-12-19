import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `332` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·164 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791118

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 164

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (9, 3), (11, 3), (3, 7), (7, 4), (18, 3),
   (3, 8), (9, 4), (11, 4), (7, 5), (3, 9),
   (3, 10), (9, 5), (18, 4), (7, 6), (11, 5),
   (3, 11), (3, 12), (9, 6), (7, 7), (3, 13),
   (11, 6), (18, 5), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 164 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     422, 383, 414, 423, 436, 415, 1152, 437, 771, 430, 773, 438,
     431, 444, 439, 1156, 445, 775, 462, 781, 446, 463, 476, 447,
     1164, 477, 783, 486, 791, 478, 487, 500, 479, 1174, 501, 807,
     494, 799, 502, 495, 508, 503, 1182, 509, 815, 828, 823, 510,
     829, 1198, 511, 1206, 830, 847, 860, 831, 900, 861, 912, 870,
     1214, 862, 871, 884]
  , [     863, 908, 885, 916, 878, 1246, 886, 879, 892, 887, 918, 893,
     924, 919, 1270, 894, 1276, 934, 895, 926, 935, 948, 927, 1278,
     949, 2051, 942, 2053, 950, 943, 956, 951, 1412, 957, 1424, 974,
     2061, 958, 975, 988, 959, 1420, 989, 1428, 998, 2071, 990, 999,
     1012, 991, 1430, 1013, 1436, 1006, 2079, 1014, 1007, 1020, 1015, 1438,
     1021, 1460, 1439, 2103]
  , [     1022, 1795, 1454, 1023, 1462, 1455, 1468, 1463, 2111, 1469, 1799, 1486,
     1805, 1470, 1487, 1500, 1471, 2143, 1501, 1807, 1510, 1815, 1502, 1511,
     1524, 1503, 2167, 1525, 1831, 1518, 1823, 1526, 1519, 1532, 1527, 2175,
     1533, 1839, 1852, 1847, 1534, 1853, 2307, 1535, 2309, 1854, 1871, 1884,
     1855, 1924, 1885, 1936, 1894, 2317, 1886, 1895, 1908, 1887, 1932, 1909,
     1940, 1902, 2327, 1910]
  , [     1903, 1916, 1911, 1942, 1917, 1948, 1943, 2335, 1918, 2287, 1958, 1919,
     1950, 1959, 1972, 1951, 2359, 1973, 2365, 1966, 2303, 1974, 1967, 1980,
     1975, 2367, 1981, 2397, 1998, 2406, 1982, 1999, 2012, 1983, 2399, 2013,
     2421, 2022, 2414, 2014, 2023, 2036, 2015, 2423, 2037, 2429, 2030, 2455,
     2038, 2031, 2044, 2039, 2431, 2045, 2471, 2484, 2463, 2046, 2485, 2819,
     2047, 2821, 2486, 2479]
  , [     2492, 2487, 3204, 2493, 2823, 2510, 2829, 2494, 2511, 2524, 2495, 3212,
     2525, 2831, 2534, 2839, 2526, 2535, 2548, 2527, 3222, 2549, 2855, 2542,
     2847, 2550, 2543, 2556, 2551, 3230, 2557, 2863, 2876, 2871, 2558, 2877,
     3246, 2559, 3254, 2878, 2895, 2908, 2879, 2948, 2909, 2960, 2918, 3262,
     2910, 2919, 2932, 2911, 2956, 2933, 2964, 2926, 3294, 2934, 2927, 2940,
     2935, 2966, 2941, 2972]
  , [     2967, 3318, 2942, 3324, 2982, 2943, 2974, 2983, 2996, 2975, 3326, 2997]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 332,
    maskSum lsU (getMask i) = i + 164 := by decide

theorem M_ok : ∀ i ∈ Finset.range 332,
    maskSum lsU (getMask i) = i + 164 := by
  intro i hi
  have hi' : i < 332 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 164 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791118
