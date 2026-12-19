import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `532` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·126 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 126

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (3, 5), (16, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (13, 3), (16, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (13, 4), (3, 10),
   (9, 5), (16, 4), (11, 5), (3, 11), (13, 5),
   (3, 12), (9, 6), (16, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 657 + 126 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     159, 225, 182, 175, 186, 183, 216, 187, 528, 217, 227, 206,
     233, 190, 207, 218, 191, 530, 219, 231, 242, 235, 248, 243,
     222, 249, 534, 223, 538, 246, 239, 250, 247, 562, 251, 568,
     384, 542, 569, 385, 254, 609, 566, 255, 570, 386, 600, 392,
     387, 400, 393, 590, 401, 574, 390, 417, 394, 391, 402, 395,
     408, 403, 632, 409]
  , [     419, 398, 425, 406, 399, 410, 407, 634, 411, 423, 434, 427,
     440, 435, 414, 441, 638, 415, 481, 438, 431, 442, 439, 472,
     443, 656, 473, 483, 462, 489, 446, 463, 474, 447, 658, 475,
     487, 498, 491, 504, 499, 478, 505, 662, 479, 666, 502, 495,
     506, 503, 690, 507, 696, 691, 670, 697, 1143, 510, 737, 694,
     511, 698, 695, 728]
  , [     699, 2051, 729, 739, 718, 745, 702, 719, 730, 703, 1161, 731,
     743, 754, 747, 760, 755, 734, 761, 1163, 735, 1171, 758, 751,
     762, 759, 1193, 763, 1167, 896, 1175, 2078, 897, 766, 1202, 1195,
     767, 1203, 898, 1209, 904, 899, 912, 905, 1199, 913, 1207, 902,
     929, 906, 903, 914, 907, 920, 915, 1231, 921, 931, 910, 937,
     918, 911, 922, 919]
  , [     1267, 923, 935, 946, 939, 952, 947, 926, 953, 1271, 927, 993,
     950, 943, 954, 951, 984, 955, 1633, 985, 995, 974, 1001, 958,
     975, 986, 959, 1417, 987, 999, 1010, 1003, 1016, 1011, 990, 1017,
     1419, 991, 1427, 1014, 1007, 1018, 1015, 1449, 1019, 1423, 1434, 1431,
     1658, 1435, 1022, 1458, 1451, 1023, 1459, 1438, 1465, 1662, 1439, 1505,
     1462, 1455, 1466, 1463]
  , [     1496, 1467, 1680, 1497, 1507, 1486, 1513, 1470, 1487, 1498, 1471, 1682,
     1499, 1511, 1522, 1515, 1528, 1523, 1502, 1529, 1686, 1503, 1690, 1526,
     1519, 1530, 1527, 1714, 1531, 1720, 1715, 1694, 1721, 2648, 1534, 1761,
     1718, 1535, 1722, 1719, 1752, 1723, 2465, 1753, 1763, 1742, 1769, 1726,
     1743, 1754, 1727, 2467, 1755, 1767, 1778, 1771, 1784, 1779, 1758, 1785,
     2471, 1759, 2475, 1782]
  , [     1775, 1786, 1783, 2686, 1787, 2529, 1920, 2479, 2490, 1921, 1790, 2491,
     2704, 1791, 2531, 1922, 2537, 1928, 1923, 1936, 1929, 2706, 1937, 2535,
     1926, 1953, 1930, 1927, 1938, 1931, 1944, 1939, 2714, 1945, 1955, 1934,
     1961, 1942, 1935, 1946, 1943, 2718, 1947, 1959, 1970, 1963, 1976, 1971,
     1950, 1977, 2776, 1951, 2017, 1974, 1967, 1978, 1975, 2008, 1979, 2778,
     2009, 2019, 1998, 2025]
  , [     1982, 1999, 2010, 1983, 2782, 2011, 2023, 2034, 2027, 2040, 2035, 2014,
     2041, 3241, 2015, 3215, 2038, 2031, 2042, 2039, 2814, 2043, 3243, 2815,
     3251, 2946, 3257, 2046, 2947, 2960, 2047, 3247, 2961, 3255, 2950, 2977,
     2954, 2951, 2962, 2955, 2968, 2963, 3279, 2969, 2979, 2958, 2985, 2966,
     2959, 2970, 2967, 3315, 2971, 2983, 2994, 2987, 3000, 2995, 2974, 3001,
     3319, 2975, 3041, 2998]
  , [     2991, 3002, 2999, 3032, 3003, 3681, 3033, 3043, 3022, 3049, 3006, 3023,
     3034, 3007, 3465, 3035, 3047, 3058, 3051, 3064, 3059, 3038, 3065, 3467,
     3039, 3475, 3062, 3055, 3066, 3063, 3497, 3067, 3471, 3482, 3479, 3706,
     3483, 3070, 3506, 3499, 3071, 3507, 3486, 3513, 3710, 3487, 3553, 3510,
     3503, 3514, 3511, 3544, 3515, 3728, 3545, 3555, 3534, 3561, 3518, 3535,
     3546, 3519, 3730, 3547]
  , [     3559, 3570, 3563, 3576, 3571, 3550, 3577, 3734, 3551, 3738, 3574, 3567,
     3578, 3575, 3762, 3579, 3768, 3763, 3742, 3769]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 532,
    maskSum lsU (getMask i) = i + 126 := by decide

theorem M_ok : ∀ i ∈ Finset.range 532,
    maskSum lsU (getMask i) = i + 126 := by
  intro i hi
  have hi' : i < 532 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 126 ≤ n → n ≤ 657 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base39111316
