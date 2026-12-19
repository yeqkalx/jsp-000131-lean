import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 14, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 14, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `426` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·183 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101418

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 14, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 183

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (14, 1),
   (18, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (14, 1),
   (18, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (14, 2), (3, 5), (18, 2), (3, 6), (9, 3),
   (10, 3), (3, 7), (14, 3), (18, 3), (3, 8),
   (9, 4), (10, 4), (3, 9), (14, 4), (3, 10),
   (9, 5), (10, 5), (18, 4), (3, 11), (3, 12),
   (9, 6), (14, 5), (10, 6), (3, 13), (18, 5),
   (3, 14), (9, 7), (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 608 + 183 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     391, 395, 402, 408, 638, 403, 409, 398, 648, 419, 399, 406,
     410, 1024, 407, 411, 426, 650, 423, 427, 434, 414, 664, 435,
     415, 430, 654, 455, 431, 438, 442, 666, 439, 443, 462, 682,
     483, 463, 470, 446, 670, 471, 447, 490, 686, 487, 491, 498,
     478, 698, 499, 479, 494, 718, 1074, 495, 502, 506, 702, 503,
     507, 703, 746, 1078]
  , [     743, 747, 510, 734, 1102, 511, 735, 750, 1110, 1086, 751, 758,
     762, 1130, 759, 763, 1131, 1138, 897, 2066, 1139, 766, 1134, 2073,
     767, 904, 1142, 899, 905, 912, 1147, 2071, 913, 902, 906, 2087,
     903, 907, 914, 920, 1160, 915, 921, 910, 1168, 931, 911, 918,
     922, 1162, 919, 923, 938, 1170, 935, 939, 946, 926, 1166, 947,
     927, 942, 1174, 967]
  , [     943, 950, 954, 1194, 951, 955, 974, 1202, 995, 975, 982, 958,
     1198, 983, 959, 1002, 1206, 999, 1003, 1010, 990, 1230, 1011, 991,
     1006, 1238, 1214, 1007, 1014, 1018, 1258, 1015, 1019, 1259, 1266, 1246,
     1594, 1267, 1022, 1262, 1614, 1023, 1263, 1270, 1274, 1598, 1271, 1275,
     1599, 1642, 1409, 1639, 1643, 1278, 1630, 2206, 1279, 1416, 1646, 1411,
     1417, 1424, 1654, 1658]
  , [     1425, 1414, 1418, 2235, 1415, 1419, 1426, 1432, 1662, 1427, 1433, 1422,
     1672, 1443, 1423, 1430, 1434, 2290, 1431, 1435, 1450, 1674, 1447, 1451,
     1458, 1438, 1688, 1459, 1439, 1454, 1678, 1479, 1455, 1462, 1466, 1690,
     1463, 1467, 1486, 1706, 1507, 1487, 1494, 1470, 1694, 1495, 1471, 1514,
     1710, 1511, 1515, 1522, 1502, 1722, 1523, 1503, 1518, 1742, 2446, 1519,
     1526, 1530, 1726, 1527]
  , [     1531, 1727, 1770, 2474, 1767, 1771, 1534, 1758, 2462, 1535, 1759, 1774,
     2478, 2702, 1775, 1782, 1786, 2490, 1783, 1787, 2491, 2510, 1921, 2531,
     2511, 1790, 2494, 2718, 1791, 1928, 2538, 1923, 1929, 1936, 2546, 2526,
     1937, 1926, 1930, 2542, 1927, 1931, 1938, 1944, 2554, 1939, 1945, 1934,
     2751, 1955, 1935, 1942, 1946, 2558, 1943, 1947, 1962, 2783, 1959, 1963,
     1970, 1950, 2806, 1971]
  , [     1951, 1966, 2811, 1991, 1967, 1974, 1978, 3187, 1975, 1979, 1998, 2815,
     2019, 1999, 2006, 1982, 2960, 2007, 1983, 2026, 2950, 2023, 2027, 2034,
     2014, 2962, 2035, 2015, 2030, 2969, 2958, 2031, 2038, 2042, 2966, 2039,
     2043, 2967, 2971, 2986, 3218, 2983, 2046, 2994, 2974, 2047, 2995, 2975,
     2990, 3222, 3015, 2991, 2998, 3002, 3242, 2999, 3003, 3022, 3250, 3043,
     3023, 3030, 3006, 3246]
  , [     3031, 3007, 3050, 3254, 3047, 3051, 3058, 3038, 3278, 3059, 3039, 3054,
     3286, 3262, 3055, 3062, 3066, 3306, 3063, 3067, 3307, 3314, 3294, 3642,
     3315, 3070, 3310, 3662, 3071, 3311, 3318, 3322, 3646, 3319, 3323, 3647,
     3690, 3457, 3687, 3691, 3326, 3678]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 426,
    maskSum lsU (getMask i) = i + 183 := by decide

theorem M_ok : ∀ i ∈ Finset.range 426,
    maskSum lsU (getMask i) = i + 183 := by
  intro i hi
  have hi' : i < 426 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 183 ≤ n → n ≤ 608 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 183), ?_⟩
  have h := M_ok (n - 183) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 183 ≤ n → n + 183 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 183 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 183 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (183 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101418
