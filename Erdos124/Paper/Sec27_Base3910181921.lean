import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 18, 19, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 18, 19, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `370` entries for the `12` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·126 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3910181921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 18, 19, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 126

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (18, 1),
   (19, 1), (21, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (18, 1),
   (19, 1), (21, 1), (3, 3), (3, 4), (9, 2),
   (10, 2), (3, 5), (18, 2), (19, 2), (21, 2),
   (3, 6), (9, 3), (10, 3), (3, 7), (18, 3),
   (3, 8), (9, 4), (19, 3), (21, 3), (10, 4),
   (3, 9), (3, 10), (9, 5), (10, 5), (18, 4),
   (19, 4), (3, 11), (21, 4), (3, 12), (9, 6),
   (10, 6), (3, 13), (18, 5), (19, 5), (21, 5),
   (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 126 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     390, 286, 302, 338, 287, 303, 339, 335, 361, 402, 310, 314,
     342, 311, 315, 343, 347, 363, 406, 410, 318, 407, 350, 319,
     455, 351, 367, 1129, 414, 430, 466, 374, 378, 467, 375, 379,
     768, 438, 442, 470, 439, 382, 471, 475, 383, 770, 776, 446,
     771, 478, 447, 1146, 479, 495, 774, 778, 1206, 775, 502, 506,
     833, 503, 507, 786]
  , [     782, 808, 787, 783, 510, 835, 841, 511, 790, 794, 810, 791,
     795, 811, 839, 843, 1271, 902, 798, 814, 850, 799, 815, 851,
     847, 873, 914, 822, 826, 854, 823, 827, 855, 859, 875, 918,
     922, 830, 919, 862, 831, 967, 863, 879, 1385, 926, 942, 978,
     886, 890, 979, 887, 891, 1387, 950, 954, 982, 951, 894, 983,
     987, 895, 1391, 2056]
  , [     958, 1454, 990, 959, 1402, 991, 1007, 1403, 1792, 1462, 1466, 1014,
     1018, 1406, 1015, 1019, 1407, 1794, 1800, 1470, 1795, 1022, 1471, 2121,
     1023, 1519, 1798, 1802, 2071, 1799, 1526, 1530, 1857, 1527, 1531, 1810,
     1806, 1832, 1811, 1807, 1534, 1859, 1865, 1535, 1814, 1818, 1834, 1815,
     1819, 1835, 1863, 1867, 2198, 1926, 1822, 1838, 1874, 1823, 1839, 1875,
     1871, 1897, 1938, 1846]
  , [     1850, 1878, 1847, 1851, 1879, 1883, 1899, 1942, 1946, 1854, 1943, 1886,
     1855, 1991, 1887, 1903, 2312, 1950, 1966, 2002, 1910, 1914, 2003, 1911,
     1915, 2314, 1974, 1978, 2006, 1975, 1918, 2007, 2011, 1919, 2318, 2344,
     1982, 2319, 2014, 1983, 2377, 2015, 2031, 2330, 2346, 2327, 2331, 2038,
     2042, 2379, 2039, 2043, 2334, 2350, 2386, 2335, 2351, 2046, 2383, 2409,
     2047, 2358, 2362, 2390]
  , [     2359, 2363, 2391, 2395, 2411, 2454, 2458, 2366, 2455, 2398, 2367, 2503,
     2399, 2415, 3177, 2462, 2478, 2514, 2422, 2426, 2515, 2423, 2427, 2816,
     2486, 2490, 2518, 2487, 2430, 2519, 2523, 2431, 2818, 2824, 2494, 2819,
     2526, 2495, 3194, 2527, 2543, 2822, 2826, 3254, 2823, 2550, 2554, 2881,
     2551, 2555, 2834, 2830, 2856, 2835, 2831, 2558, 2883, 2889, 2559, 2838,
     2842, 2858, 2839, 2843]
  , [     2859, 2887, 2891, 3319, 2950, 2846, 2862, 2898, 2847, 2863, 2899, 2895,
     2921, 2962, 2870, 2874, 2902, 2871, 2875, 2903, 2907, 2923, 2966, 2970,
     2878, 2967, 2910, 2879, 3015, 2911, 2927, 3433, 2974, 2990, 3026, 2934,
     2938, 3027, 2935, 2939, 3435, 2998, 3002, 3030, 2999, 2942, 3031, 3035,
     2943, 3439]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 370,
    maskSum lsU (getMask i) = i + 126 := by decide

theorem M_ok : ∀ i ∈ Finset.range 370,
    maskSum lsU (getMask i) = i + 126 := by
  intro i hi
  have hi' : i < 370 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 126 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 126), ?_⟩
  have h := M_ok (n - 126) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 126 ≤ n → n + 126 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 126 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 126 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (126 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3910181921
