import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `383` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·164 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 164

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5), (7, 3), (19, 2), (3, 6),
   (9, 3), (3, 7), (13, 3), (7, 4), (3, 8),
   (9, 4), (19, 3), (7, 5), (3, 9), (13, 4),
   (3, 10), (9, 5), (7, 6), (19, 4), (3, 11),
   (13, 5), (3, 12), (9, 6), (7, 7), (3, 13),
   (19, 5), (3, 14), (9, 7), (13, 6), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 546 + 164 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     413, 382, 452, 428, 383, 434, 429, 415, 435, 454, 430, 460,
     455, 431, 438, 468, 444, 439, 462, 445, 788, 463, 470, 446,
     476, 471, 447, 477, 486, 796, 492, 478, 498, 493, 479, 499,
     798, 494, 813, 799, 495, 502, 814, 508, 503, 815, 509, 852,
     828, 823, 510, 829, 1071, 511, 854, 830, 860, 855, 831, 861,
     870, 1110, 876, 862]
  , [     882, 877, 863, 883, 909, 878, 915, 1138, 879, 886, 960, 892,
     887, 961, 893, 919, 1142, 925, 894, 964, 940, 895, 946, 941,
     927, 947, 966, 942, 972, 967, 943, 950, 980, 956, 951, 974,
     957, 1199, 975, 982, 958, 988, 983, 959, 989, 998, 1238, 1004,
     990, 1010, 1005, 991, 1011, 1308, 1006, 1246, 1266, 1007, 1014, 1267,
     1020, 1015, 1325, 1021]
  , [     1263, 1270, 1326, 1022, 1271, 1327, 1023, 1364, 1340, 1335, 1278, 1341,
     2141, 1279, 1366, 1342, 1372, 1367, 1343, 1373, 1382, 2189, 1388, 1374,
     1394, 1389, 1375, 1395, 1421, 1390, 1427, 2173, 1391, 1398, 1472, 1404,
     1399, 1473, 1405, 1431, 2221, 1437, 1406, 1476, 1452, 1407, 1458, 1453,
     1439, 1459, 1478, 1454, 1484, 1479, 1455, 1462, 1492, 1468, 1463, 1486,
     1469, 1812, 1487, 1494]
  , [     1470, 1500, 1495, 1471, 1501, 1510, 1820, 1516, 1502, 1522, 1517, 1503,
     1523, 1822, 1518, 1837, 1823, 1519, 1526, 1838, 1532, 1527, 1839, 1533,
     1876, 1852, 1847, 1534, 1853, 2397, 1535, 1878, 1854, 1884, 1879, 1855,
     1885, 1894, 2445, 1900, 1886, 1906, 1901, 1887, 1907, 1933, 1902, 1939,
     2429, 1903, 1910, 1984, 1916, 1911, 1985, 1917, 1943, 2477, 1949, 1918,
     1988, 1964, 1919, 1970]
  , [     1965, 1951, 1971, 1990, 1966, 1996, 1991, 1967, 1974, 2004, 1980, 1975,
     1998, 1981, 2525, 1999, 2006, 1982, 2012, 2007, 1983, 2013, 2022, 2846,
     2028, 2014, 2034, 2029, 2015, 2035, 2556, 2030, 2863, 2557, 2031, 2038,
     2871, 2044, 2039, 3119, 2045, 2902, 2878, 2908, 2046, 2879, 2909, 2047,
     3158, 2924, 2910, 2930, 2925, 2911, 2931, 2957, 2926, 2963, 3186, 2927,
     2934, 3008, 2940, 2935]
  , [     3009, 2941, 2967, 3190, 2973, 2942, 3012, 2988, 2943, 2994, 2989, 2975,
     2995, 3014, 2990, 3020, 3015, 2991, 2998, 3028, 3004, 2999, 3022, 3005,
     3247, 3023, 3030, 3006, 3036, 3031, 3007, 3037, 3046, 3286, 3052, 3038,
     3058, 3053, 3039, 3059, 3356, 3054, 3294, 3314, 3055, 3062, 3315, 3068,
     3063, 3373, 3069, 3311, 3318, 3374, 3070, 3319, 3375, 3071, 3412, 3388,
     3383, 3326, 3389]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 383,
    maskSum lsU (getMask i) = i + 164 := by decide

theorem M_ok : ∀ i ∈ Finset.range 383,
    maskSum lsU (getMask i) = i + 164 := by
  intro i hi
  have hi' : i < 383 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 164 ≤ n → n ≤ 546 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791319
