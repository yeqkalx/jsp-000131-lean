import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `424` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·160 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791424

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 160

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (7, 3), (24, 2), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (3, 8),
   (9, 4), (24, 3), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (24, 4),
   (3, 12), (9, 6), (14, 5), (7, 7), (3, 13),
   (3, 14), (9, 7), (7, 8), (14, 6), (24, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 583 + 160 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     367, 418, 374, 407, 380, 375, 421, 381, 432, 414, 422, 382,
     415, 423, 383, 429, 455, 436, 435, 430, 437, 467, 431, 469,
     438, 463, 444, 439, 482, 445, 471, 483, 477, 446, 796, 496,
     447, 486, 497, 479, 487, 798, 493, 817, 500, 499, 494, 501,
     839, 495, 819, 502, 821, 508, 503, 853, 509, 847, 828, 823,
     510, 829, 855, 511]
  , [     861, 830, 1046, 880, 831, 870, 881, 863, 871, 1091, 877, 915,
     884, 883, 878, 885, 1105, 879, 930, 886, 919, 892, 887, 933,
     893, 944, 926, 934, 894, 927, 935, 895, 941, 967, 948, 947,
     942, 949, 979, 943, 981, 950, 975, 956, 951, 994, 957, 983,
     995, 989, 958, 1135, 1008, 959, 998, 1009, 991, 999, 1149, 1005,
     1182, 1012, 1011, 1006]
  , [     1013, 1151, 1007, 1223, 1014, 1203, 1020, 1015, 1235, 1021, 1237, 1206,
     1231, 1022, 1207, 1250, 1023, 1239, 1251, 1245, 1214, 1308, 1264, 1215,
     1254, 1265, 1247, 1255, 1310, 1261, 1329, 1268, 1267, 1262, 1269, 1351,
     1263, 1331, 1270, 1333, 1276, 1271, 1365, 1277, 1359, 1340, 1335, 1278,
     1341, 1367, 1279, 1373, 1342, 2222, 1392, 1343, 1382, 1393, 1375, 1383,
     2236, 1389, 1427, 1396]
  , [     1395, 1390, 1397, 2238, 1391, 1442, 1398, 1431, 1404, 1399, 1445, 1405,
     1456, 1438, 1446, 1406, 1439, 1447, 1407, 1453, 1479, 1460, 1459, 1454,
     1461, 1491, 1455, 1493, 1462, 1487, 1468, 1463, 1506, 1469, 1495, 1507,
     1501, 1470, 1820, 1520, 1471, 1510, 1521, 1503, 1511, 1822, 1517, 1841,
     1524, 1523, 1518, 1525, 1863, 1519, 1843, 1526, 1845, 1532, 1527, 1877,
     1533, 1871, 1852, 1847]
  , [     1534, 1853, 1879, 1535, 1885, 1854, 2478, 1904, 1855, 1894, 1905, 1887,
     1895, 2492, 1901, 1939, 1908, 1907, 1902, 1909, 2494, 1903, 1954, 1910,
     1943, 1916, 1911, 1957, 1917, 1968, 1950, 1958, 1918, 1951, 1959, 1919,
     1965, 1991, 1972, 1971, 1966, 1973, 2003, 1967, 2005, 1974, 1999, 1980,
     1975, 2018, 1981, 2007, 2019, 2013, 1982, 2879, 2032, 1983, 2022, 2033,
     2015, 2023, 2963, 2029]
  , [     2931, 2036, 2035, 2030, 2037, 2978, 2031, 2967, 2038, 2935, 2044, 2039,
     2992, 2045, 2982, 2942, 2975, 2046, 2943, 2989, 2047, 2996, 2995, 2990,
     2997, 3027, 2991, 3029, 2998, 3023, 3004, 2999, 3042, 3005, 3031, 3043,
     3037, 3006, 3183, 3056, 3007, 3046, 3057, 3039, 3047, 3197, 3053, 3230,
     3060, 3059, 3054, 3061, 3199, 3055, 3271, 3062, 3251, 3068, 3063, 3283,
     3069, 3285, 3254, 3279]
  , [     3070, 3255, 3298, 3071, 3287, 3299, 3293, 3262, 3356, 3312, 3263, 3302,
     3313, 3295, 3303, 3358, 3309, 3377, 3316, 3315, 3310, 3317, 3399, 3311,
     3379, 3318, 3381, 3324, 3319, 3413, 3325, 3407, 3388, 3383, 3326, 3389,
     3415, 3327, 3421, 3390]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 424,
    maskSum lsU (getMask i) = i + 160 := by decide

theorem M_ok : ∀ i ∈ Finset.range 424,
    maskSum lsU (getMask i) = i + 160 := by
  intro i hi
  have hi' : i < 424 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 160 ≤ n → n ≤ 583 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 160), ?_⟩
  have h := M_ok (n - 160) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 160 ≤ n → n + 160 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 160 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 160 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (160 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791424
