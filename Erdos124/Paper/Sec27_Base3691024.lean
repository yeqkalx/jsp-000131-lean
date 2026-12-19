import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `387` entries for the `12` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·108 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691024

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 108

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (24, 2), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (24, 3), (3, 9),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (6, 7), (24, 4), (3, 12), (9, 6), (10, 6),
   (3, 13), (6, 8), (3, 14), (9, 7), (24, 5),
   (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 494 + 108 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     237, 245, 1040, 238, 246, 1041, 239, 247, 1042, 293, 253, 1043,
     294, 254, 1045, 295, 255, 1046, 301, 309, 1047, 302, 310, 1053,
     303, 311, 1054, 335, 317, 1055, 354, 318, 1074, 355, 319, 1075,
     357, 351, 1077, 358, 370, 1078, 359, 371, 1079, 365, 373, 1085,
     366, 374, 1086, 367, 375, 1087, 429, 381, 1119, 430, 382, 1138,
     431, 383, 1139, 463]
  , [     445, 1141, 482, 446, 1142, 483, 447, 1143, 485, 479, 1149, 486,
     498, 1150, 487, 499, 1151, 493, 501, 1213, 494, 502, 1214, 495,
     503, 1215, 805, 509, 1247, 806, 510, 1266, 807, 511, 1267, 813,
     821, 1269, 814, 822, 1270, 815, 823, 1271, 847, 829, 1277, 866,
     830, 1278, 867, 831, 1279, 869, 863, 1333, 870, 882, 1334, 871,
     883, 1335, 877, 885]
  , [     1341, 878, 886, 1342, 879, 887, 1343, 941, 893, 1375, 942, 894,
     1394, 943, 895, 1395, 975, 957, 1397, 994, 958, 1398, 995, 959,
     1399, 997, 991, 1405, 998, 1010, 1406, 999, 1011, 1407, 1005, 1013,
     1469, 1006, 1014, 1470, 1007, 1015, 1471, 2149, 1021, 1503, 2150, 1022,
     1522, 2151, 1023, 1523, 2157, 1517, 1525, 2158, 1518, 1526, 2159, 1519,
     1527, 2221, 1829, 1533]
  , [     2222, 1830, 1534, 2223, 1831, 1535, 2255, 1837, 1845, 2274, 1838, 1846,
     2275, 1839, 1847, 2277, 1871, 1853, 2278, 1890, 1854, 2279, 1891, 1855,
     2285, 1893, 1887, 2286, 1894, 1906, 2287, 1895, 1907, 2341, 1901, 1909,
     2342, 1902, 1910, 2343, 1903, 1911, 2349, 1965, 1917, 2350, 1966, 1918,
     2351, 1967, 1919, 2383, 1999, 1981, 2402, 2018, 1982, 2403, 2019, 1983,
     2405, 2021, 2015, 2406]
  , [     2022, 2034, 2407, 2023, 2035, 2413, 2029, 2037, 2414, 2030, 2038, 2415,
     2031, 2039, 2477, 2429, 2045, 2478, 2430, 2046, 2479, 2431, 2047, 2511,
     2493, 3189, 2530, 2494, 3190, 2531, 2495, 3191, 2533, 2527, 3197, 2534,
     2546, 3198, 2535, 2547, 3199, 2541, 2549, 3261, 2542, 2550, 3262, 2543,
     2551, 3263, 2853, 2557, 3295, 2854, 2558, 3314, 2855, 2559, 3315, 2861,
     2869, 3317, 2862, 2870]
  , [     3318, 2863, 2871, 3319, 2895, 2877, 3325, 2914, 2878, 3326, 2915, 2879,
     3327, 2917, 2911, 3381, 2918, 2930, 3382, 2919, 2931, 3383, 2925, 2933,
     3389, 2926, 2934, 3390, 2927, 2935, 3391, 2989, 2941, 3423, 2990, 2942,
     3442, 2991, 2943, 3443, 3023, 3005, 3445, 3042, 3006, 3446, 3043, 3007,
     3447, 3045, 3039, 3453, 3046, 3058, 3454, 3047, 3059, 3455, 3053, 3061,
     3517, 3054, 3062, 3518]
  , [     3055, 3063, 3519]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 387,
    maskSum lsU (getMask i) = i + 108 := by decide

theorem M_ok : ∀ i ∈ Finset.range 387,
    maskSum lsU (getMask i) = i + 108 := by
  intro i hi
  have hi' : i < 387 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 108 ≤ n → n ≤ 494 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 108), ?_⟩
  have h := M_ok (n - 108) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 108 ≤ n → n + 108 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 108 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 108 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (108 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691024
