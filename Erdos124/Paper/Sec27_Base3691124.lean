import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 11, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 11, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `387` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·119 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691124

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 11, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 119

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (11, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (11, 2), (6, 3), (3, 5), (24, 2), (3, 6),
   (9, 3), (6, 4), (11, 3), (3, 7), (3, 8),
   (9, 4), (6, 5), (24, 3), (11, 4), (3, 9),
   (6, 6), (3, 10), (9, 5), (11, 5), (3, 11),
   (6, 7), (24, 4), (3, 12), (9, 6), (3, 13),
   (6, 8), (11, 6), (3, 14), (9, 7), (24, 5),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 505 + 119 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     253, 294, 1024, 254, 295, 1025, 255, 301, 1026, 309, 302, 1027,
     310, 303, 1029, 311, 335, 1030, 317, 354, 1031, 318, 355, 1037,
     319, 357, 1038, 351, 358, 1039, 370, 359, 1058, 371, 365, 1059,
     373, 366, 1061, 374, 367, 1062, 375, 429, 1063, 381, 430, 1069,
     382, 431, 1070, 383, 463, 1071, 445, 482, 1103, 446, 483, 1122,
     447, 485, 1123, 479]
  , [     486, 1125, 498, 487, 1126, 499, 493, 1127, 501, 494, 1133, 502,
     495, 1134, 503, 805, 1135, 509, 806, 1197, 510, 807, 1198, 511,
     813, 1199, 821, 814, 1231, 822, 815, 1250, 823, 847, 1251, 829,
     866, 1253, 830, 867, 1254, 831, 869, 1255, 863, 870, 1261, 882,
     871, 1262, 883, 877, 1263, 885, 878, 1317, 886, 879, 1318, 887,
     941, 1319, 893, 942]
  , [     1325, 894, 943, 1326, 895, 975, 1327, 957, 994, 1359, 958, 995,
     1378, 959, 997, 1379, 991, 998, 1381, 1010, 999, 1382, 1011, 1005,
     1383, 1013, 1006, 1389, 1014, 1007, 1390, 1015, 1398, 1391, 1021, 1399,
     1453, 1022, 1405, 1454, 1023, 1406, 1455, 2165, 1407, 1487, 2166, 1469,
     1506, 2167, 1470, 1507, 2173, 1471, 1509, 2174, 1503, 1510, 2175, 1522,
     1511, 2237, 1523, 1517]
  , [     2238, 1525, 1518, 2239, 1526, 1519, 2271, 1527, 1829, 2290, 1533, 1830,
     2291, 1534, 1831, 2293, 1535, 1837, 2294, 1845, 1838, 2295, 1846, 1839,
     2301, 1847, 1871, 2302, 1853, 1890, 2303, 1854, 1891, 2357, 1855, 1893,
     2358, 1887, 1894, 2359, 1906, 1895, 2365, 1907, 1901, 2366, 1909, 1902,
     2367, 1910, 1903, 2399, 1911, 1965, 2418, 1917, 1966, 2419, 1918, 1967,
     2421, 1919, 1999, 2422]
  , [     1981, 2018, 2423, 1982, 2019, 2429, 1983, 2021, 2430, 2015, 2022, 2431,
     2034, 2023, 2493, 2035, 2029, 2494, 2037, 2030, 2495, 2038, 2031, 2527,
     2039, 3173, 2546, 2045, 3174, 2547, 2046, 3175, 2549, 2047, 3181, 2550,
     2543, 3182, 2551, 2853, 3183, 2557, 2854, 3245, 2558, 2855, 3246, 2559,
     2861, 3247, 2869, 2862, 3279, 2870, 2863, 3298, 2871, 2895, 3299, 2877,
     2914, 3301, 2878, 2915]
  , [     3302, 2879, 2917, 3303, 2911, 2918, 3309, 2930, 2919, 3310, 2931, 2925,
     3311, 2933, 2926, 3365, 2934, 2927, 3366, 2935, 2989, 3367, 2941, 2990,
     3373, 2942, 2991, 3374, 2943, 3023, 3375, 3005, 3042, 3407, 3006, 3043,
     3426, 3007, 3045, 3427, 3039, 3046, 3429, 3058, 3047, 3430, 3059, 3053,
     3431, 3061, 3054, 3437, 3062, 3055, 3438, 3063, 3446, 3439, 3069, 3447,
     3501, 3070, 3453, 3502]
  , [     3071, 3454, 3503]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 387,
    maskSum lsU (getMask i) = i + 119 := by decide

theorem M_ok : ∀ i ∈ Finset.range 387,
    maskSum lsU (getMask i) = i + 119 := by
  intro i hi
  have hi' : i < 387 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 119 ≤ n → n ≤ 505 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 119), ?_⟩
  have h := M_ok (n - 119) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 119 ≤ n → n + 119 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 119 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 119 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (119 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691124
