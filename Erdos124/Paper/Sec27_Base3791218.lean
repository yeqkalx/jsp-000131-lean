import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `396` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·144 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791218

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 144

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (9, 3), (12, 3), (3, 7), (7, 4), (18, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (12, 4),
   (3, 10), (9, 5), (18, 4), (7, 6), (3, 11),
   (12, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (18, 5), (12, 6), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 539 + 144 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     364, 350, 390, 365, 351, 391, 373, 366, 403, 1028, 367, 398,
     380, 375, 399, 381, 412, 407, 768, 382, 422, 769, 383, 414,
     1045, 429, 415, 772, 437, 430, 773, 460, 431, 785, 444, 439,
     780, 445, 462, 781, 484, 446, 789, 476, 447, 804, 477, 486,
     796, 492, 478, 797, 493, 479, 812, 501, 494, 813, 799, 495,
     821, 508, 503, 844]
  , [     509, 1158, 828, 823, 510, 829, 846, 511, 868, 830, 898, 860,
     831, 899, 861, 870, 1175, 876, 862, 902, 877, 863, 903, 885,
     878, 915, 1284, 879, 910, 892, 887, 911, 893, 924, 919, 1292,
     894, 934, 1293, 895, 926, 1301, 941, 927, 1316, 949, 942, 1308,
     972, 943, 1309, 956, 951, 1324, 957, 974, 1325, 996, 958, 1333,
     988, 959, 1356, 989]
  , [     998, 1340, 1004, 990, 1341, 1005, 991, 1380, 1013, 1006, 1372, 1343,
     1007, 1373, 1020, 1015, 1388, 1021, 1414, 1389, 1375, 1022, 1397, 1390,
     1023, 2148, 1391, 1422, 1404, 1399, 1423, 1405, 1436, 1431, 1792, 1406,
     1446, 1793, 1407, 1438, 2165, 1453, 1439, 1796, 1461, 1454, 1797, 1484,
     1455, 1809, 1468, 1463, 1804, 1469, 1486, 1805, 1508, 1470, 1813, 1500,
     1471, 1828, 1501, 1510]
  , [     1820, 1516, 1502, 1821, 1517, 1503, 1836, 1525, 1518, 1837, 1823, 1519,
     1845, 1532, 1527, 1868, 1533, 2278, 1852, 1847, 1534, 1853, 1870, 1535,
     1892, 1854, 1922, 1884, 1855, 1923, 1885, 1894, 2295, 1900, 1886, 1926,
     1901, 1887, 1927, 1909, 1902, 1939, 2404, 1903, 1934, 1916, 1911, 1935,
     1917, 1948, 1943, 2412, 1918, 1958, 2413, 1919, 1950, 2421, 1965, 1951,
     3076, 1973, 1966, 2428]
  , [     1996, 1967, 2429, 1980, 1975, 2816, 1981, 1998, 2817, 2020, 1982, 3093,
     2012, 1983, 2820, 2013, 2022, 2821, 2028, 2014, 2833, 2029, 2015, 2828,
     2037, 2030, 2829, 2532, 2031, 2837, 2044, 2039, 2852, 2045, 2534, 2844,
     2540, 2046, 2845, 2541, 2047, 2860, 2549, 2542, 2861, 2847, 2543, 2869,
     2556, 2551, 2892, 2557, 3206, 2876, 2871, 2558, 2877, 2894, 2559, 2916,
     2878, 2946, 2908, 2879]
  , [     2947, 2909, 2918, 3223, 2924, 2910, 2950, 2925, 2911, 2951, 2933, 2926,
     2963, 3332, 2927, 2958, 2940, 2935, 2959, 2941, 2972, 2967, 3340, 2942,
     2982, 3341, 2943, 2974, 3349, 2989, 2975, 3364, 2997, 2990, 3356, 3020,
     2991, 3357, 3004, 2999, 3372, 3005, 3022, 3373, 3044, 3006, 3381, 3036,
     3007, 3404, 3037, 3046, 3388, 3052, 3038, 3389, 3053, 3039, 3428, 3061,
     3054, 3420, 3391, 3055]
  , [     3421, 3068, 3063, 3436, 3069, 3462, 3437, 3423, 3070, 3445, 3438, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 396,
    maskSum lsU (getMask i) = i + 144 := by decide

theorem M_ok : ∀ i ∈ Finset.range 396,
    maskSum lsU (getMask i) = i + 144 := by
  intro i hi
  have hi' : i < 396 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 144 ≤ n → n ≤ 539 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791218
