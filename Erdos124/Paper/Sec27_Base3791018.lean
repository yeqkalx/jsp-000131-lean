import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `354` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·142 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791018

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 142

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (9, 3), (10, 3), (3, 7), (7, 4), (18, 3),
   (3, 8), (9, 4), (10, 4), (7, 5), (3, 9),
   (3, 10), (9, 5), (10, 5), (18, 4), (7, 6),
   (3, 11), (3, 12), (9, 6), (7, 7), (10, 6),
   (3, 13), (18, 5), (3, 14), (9, 7), (7, 8),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 142 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     358, 350, 364, 359, 351, 365, 373, 391, 403, 366, 374, 1086,
     367, 375, 406, 381, 399, 407, 421, 382, 768, 1132, 383, 414,
     428, 423, 415, 429, 437, 772, 771, 430, 438, 460, 431, 439,
     461, 445, 780, 775, 462, 446, 484, 463, 447, 485, 477, 804,
     783, 486, 478, 492, 487, 479, 493, 501, 812, 807, 494, 502,
     821, 495, 503, 814]
  , [     509, 844, 815, 823, 510, 829, 1260, 511, 846, 830, 868, 847,
     831, 869, 861, 899, 1263, 870, 862, 876, 871, 863, 877, 885,
     903, 915, 878, 886, 1342, 879, 887, 918, 893, 911, 919, 933,
     894, 1374, 1388, 895, 926, 940, 935, 927, 941, 949, 1398, 2051,
     942, 950, 972, 943, 951, 973, 957, 1406, 1792, 974, 958, 996,
     975, 959, 997, 989]
  , [     1461, 1796, 998, 990, 1004, 999, 991, 1005, 1013, 1469, 1804, 1006,
     1014, 1470, 1007, 1015, 1471, 1021, 1501, 1828, 1807, 1022, 1502, 1516,
     1023, 1503, 1517, 1525, 1836, 1831, 1518, 1526, 1845, 1519, 1527, 1838,
     1533, 1868, 1839, 1847, 1534, 1853, 2195, 1535, 1870, 1854, 1892, 1871,
     1855, 1893, 1885, 1923, 2213, 1894, 1886, 1900, 1895, 1887, 1901, 1909,
     1927, 1939, 1902, 1910]
  , [     2307, 1903, 1911, 1942, 1917, 1935, 1943, 1957, 1918, 2311, 2254, 1919,
     1950, 1964, 1959, 1951, 1965, 1973, 2319, 2278, 1966, 1974, 1996, 1967,
     1975, 1997, 1981, 2343, 2286, 1998, 1982, 2020, 1999, 1983, 2021, 2013,
     2351, 2359, 2022, 2014, 2028, 2023, 2015, 2029, 2037, 2383, 2367, 2030,
     2038, 2435, 2031, 2039, 2398, 2045, 2407, 2399, 2413, 2046, 2439, 2451,
     2047, 2422, 3134, 2415]
  , [     2423, 2454, 2429, 2447, 2455, 2469, 2430, 2816, 3180, 2431, 2462, 2476,
     2471, 2463, 2477, 2485, 2820, 2819, 2478, 2486, 2508, 2479, 2487, 2509,
     2493, 2828, 2823, 2510, 2494, 2532, 2511, 2495, 2533, 2525, 2852, 2831,
     2534, 2526, 2540, 2535, 2527, 2541, 2549, 2860, 2855, 2542, 2550, 2869,
     2543, 2551, 2862, 2557, 2892, 2863, 2871, 2558, 2877, 3308, 2559, 2894,
     2878, 2916, 2895, 2879]
  , [     2917, 2909, 2947, 3311, 2918, 2910, 2924, 2919, 2911, 2925, 2933, 2951,
     2963, 2926, 2934, 3390, 2927, 2935, 2966, 2941, 2959, 2967, 2981, 2942,
     3422, 3436, 2943, 2974, 2988, 2983, 2975, 2989, 2997, 3446]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 354,
    maskSum lsU (getMask i) = i + 142 := by decide

theorem M_ok : ∀ i ∈ Finset.range 354,
    maskSum lsU (getMask i) = i + 142 := by
  intro i hi
  have hi' : i < 354 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 142 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 142), ?_⟩
  have h := M_ok (n - 142) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 142 ≤ n → n + 142 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 142 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 142 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (142 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791018
