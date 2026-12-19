import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `438` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·164 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 164

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (13, 3), (8, 4), (16, 3),
   (3, 8), (11, 4), (3, 9), (13, 4), (8, 5),
   (3, 10), (16, 4), (11, 5), (3, 11), (8, 6),
   (13, 5), (3, 12), (16, 5), (3, 13), (11, 6),
   (8, 7), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 601 + 164 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     394, 382, 402, 395, 383, 403, 405, 589, 409, 398, 432, 406,
     399, 410, 407, 591, 411, 413, 434, 427, 429, 435, 414, 621,
     441, 415, 1042, 438, 431, 442, 439, 461, 443, 445, 656, 473,
     462, 496, 446, 463, 474, 447, 658, 475, 477, 498, 491, 493,
     499, 478, 688, 505, 479, 666, 502, 495, 506, 503, 690, 507,
     509, 691, 670, 789]
  , [     697, 510, 782, 694, 511, 698, 695, 717, 699, 701, 797, 729,
     718, 752, 702, 719, 730, 703, 799, 731, 733, 754, 747, 749,
     755, 734, 829, 761, 735, 846, 758, 751, 762, 759, 831, 763,
     765, 861, 882, 875, 877, 766, 862, 1195, 767, 863, 898, 886,
     879, 890, 887, 912, 891, 893, 913, 902, 1211, 906, 894, 914,
     907, 895, 915, 917]
  , [     1242, 921, 910, 944, 918, 911, 922, 919, 1267, 923, 925, 946,
     939, 941, 947, 926, 1274, 953, 927, 1275, 950, 943, 954, 951,
     973, 955, 957, 1584, 985, 974, 1008, 958, 975, 986, 959, 1424,
     987, 989, 1010, 1003, 1005, 1011, 990, 1426, 1017, 991, 1427, 1014,
     1007, 1018, 1015, 1456, 1019, 1021, 1434, 1431, 1615, 1435, 1022, 1458,
     1451, 1023, 1459, 1438]
  , [     1645, 1465, 1439, 2237, 1462, 1455, 1466, 1463, 1485, 1467, 1469, 1680,
     1497, 1486, 1520, 1470, 1487, 1498, 1471, 1682, 1499, 1501, 1522, 1515,
     1517, 1523, 1502, 1712, 1529, 1503, 1690, 1526, 1519, 1530, 1527, 1714,
     1531, 1533, 1715, 1694, 1813, 1721, 1534, 1806, 1718, 1535, 1722, 1719,
     1741, 1723, 1725, 1821, 1753, 1742, 1776, 1726, 1743, 1754, 1727, 1823,
     1755, 1757, 1778, 1771]
  , [     1773, 1779, 1758, 1853, 1785, 1759, 1870, 1782, 1775, 1786, 1783, 1855,
     1787, 1789, 1885, 1906, 1899, 1901, 1790, 1886, 2493, 1791, 1887, 1922,
     1910, 1903, 1914, 1911, 1936, 1915, 1917, 1937, 1926, 2539, 1930, 1918,
     1938, 1931, 1919, 1939, 1941, 2550, 1945, 1934, 1968, 1942, 1935, 1946,
     1943, 2718, 1947, 1949, 1970, 1963, 1965, 1971, 1950, 2743, 1977, 1951,
     2749, 1974, 1967, 1978]
  , [     1975, 1997, 1979, 1981, 2751, 2009, 1998, 2032, 1982, 1999, 2010, 1983,
     2782, 2011, 2013, 2034, 2027, 2029, 2035, 2014, 2807, 2041, 2015, 2813,
     2038, 2031, 2042, 2039, 2814, 2043, 2045, 2815, 2911, 2946, 2934, 2046,
     2938, 2935, 2047, 2939, 2941, 2961, 2950, 3259, 2954, 2942, 2962, 2955,
     2943, 2963, 2965, 3290, 2969, 2958, 2992, 2966, 2959, 2970, 2967, 3315,
     2971, 2973, 2994, 2987]
  , [     2989, 2995, 2974, 3322, 3001, 2975, 3323, 2998, 2991, 3002, 2999, 3021,
     3003, 3005, 3632, 3033, 3022, 3056, 3006, 3023, 3034, 3007, 3472, 3035,
     3037, 3058, 3051, 3053, 3059, 3038, 3474, 3065, 3039, 3475, 3062, 3055,
     3066, 3063, 3504, 3067, 3069, 3482, 3479, 3663, 3483, 3070, 3506, 3499,
     3071, 3507, 3486, 3693, 3513, 3487]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 438,
    maskSum lsU (getMask i) = i + 164 := by decide

theorem M_ok : ∀ i ∈ Finset.range 438,
    maskSum lsU (getMask i) = i + 164 := by
  intro i hi
  have hi' : i < 438 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 164 ≤ n → n ≤ 601 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base38111316
