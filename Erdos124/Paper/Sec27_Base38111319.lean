import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `419` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·175 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 175

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5), (19, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (19, 3), (11, 4), (3, 9), (13, 4), (8, 5),
   (3, 10), (19, 4), (11, 5), (3, 11), (8, 6),
   (13, 5), (3, 12), (3, 13), (11, 6), (8, 7),
   (19, 5), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 593 + 175 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     406, 399, 410, 407, 591, 411, 413, 1040, 426, 423, 434, 414,
     429, 435, 415, 621, 441, 430, 466, 438, 431, 442, 439, 623,
     443, 445, 657, 470, 463, 474, 446, 658, 475, 447, 659, 490,
     487, 498, 478, 493, 499, 479, 666, 505, 494, 667, 502, 495,
     506, 503, 690, 507, 509, 691, 671, 782, 697, 510, 722, 694,
     511, 698, 695, 797]
  , [     699, 701, 807, 726, 719, 730, 702, 799, 731, 703, 814, 746,
     743, 754, 734, 749, 755, 735, 829, 761, 750, 847, 758, 751,
     762, 759, 831, 763, 765, 871, 882, 862, 877, 766, 863, 898,
     767, 878, 899, 886, 879, 890, 887, 913, 891, 893, 906, 903,
     914, 907, 894, 915, 917, 895, 921, 910, 1243, 918, 911, 922,
     919, 1266, 923, 925]
  , [     1267, 938, 935, 946, 926, 941, 947, 927, 1274, 953, 942, 978,
     950, 943, 954, 951, 1389, 955, 957, 1410, 982, 975, 986, 958,
     1391, 987, 959, 1425, 1002, 999, 1010, 990, 1005, 1011, 991, 1427,
     1017, 1006, 1433, 1014, 1007, 1018, 1015, 1434, 1019, 1021, 1435, 1437,
     2207, 1450, 1022, 1458, 1438, 1023, 1459, 1439, 1645, 1465, 1454, 1490,
     1462, 1455, 1466, 1463]
  , [     1647, 1467, 1469, 1681, 1494, 1487, 1498, 1470, 1682, 1499, 1471, 1683,
     1514, 1511, 1522, 1502, 1517, 1523, 1503, 1690, 1529, 1518, 1691, 1526,
     1519, 1530, 1527, 1714, 1531, 1533, 1715, 1695, 1806, 1721, 1534, 1746,
     1718, 1535, 1722, 1719, 1821, 1723, 1725, 1831, 1750, 1743, 1754, 1726,
     1823, 1755, 1727, 1838, 1770, 1767, 1778, 1758, 1773, 1779, 1759, 1853,
     1785, 1774, 1871, 1782]
  , [     1775, 1786, 1783, 1855, 1787, 1789, 1895, 1906, 1886, 1901, 1790, 1887,
     1922, 1791, 1902, 1923, 1910, 1903, 1914, 1911, 1937, 1915, 1917, 1930,
     1927, 1938, 1931, 1918, 1939, 1941, 1919, 1945, 1934, 2550, 1942, 1935,
     1946, 1943, 2555, 1947, 1949, 2719, 1962, 1959, 1970, 1950, 1965, 1971,
     1951, 2743, 1977, 1966, 2002, 1974, 1967, 1978, 1975, 2750, 1979, 1981,
     2751, 2006, 1999, 2010]
  , [     1982, 2782, 2011, 1983, 2783, 2026, 2023, 2034, 2014, 2029, 2035, 2015,
     2807, 2041, 2030, 2813, 2038, 2031, 2042, 2039, 2814, 2043, 2045, 2815,
     2926, 2947, 2934, 2046, 2938, 2935, 2047, 2939, 2941, 2954, 2951, 2962,
     2955, 2942, 2963, 2965, 2943, 2969, 2958, 3291, 2966, 2959, 2970, 2967,
     3314, 2971, 2973, 3315, 2986, 2983, 2994, 2974, 2989, 2995, 2975, 3322,
     3001, 2990, 3026, 2998]
  , [     2991, 3002, 2999, 3437, 3003, 3005, 3458, 3030, 3023, 3034, 3006, 3439,
     3035, 3007, 3473, 3050, 3047, 3058, 3038, 3053, 3059, 3039, 3475, 3065,
     3054, 3481, 3062, 3055, 3066, 3063, 3482, 3067, 3069, 3483, 3485]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 419,
    maskSum lsU (getMask i) = i + 175 := by decide

theorem M_ok : ∀ i ∈ Finset.range 419,
    maskSum lsU (getMask i) = i + 175 := by
  intro i hi
  have hi' : i < 419 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 175 ≤ n → n ≤ 593 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 175), ?_⟩
  have h := M_ok (n - 175) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 175 ≤ n → n + 175 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 175 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 175 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (175 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111319
