import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `692` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·67 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 67

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2), (3, 5), (18, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (15, 3), (8, 4), (18, 3),
   (3, 8), (11, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (18, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (15, 5), (3, 13), (11, 6), (18, 5),
   (8, 7), (3, 14), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 758 + 67 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     107, 109, 116, 94, 115, 117, 95, 121, 131, 111, 118, 137,
     122, 119, 134, 123, 125, 135, 161, 139, 141, 126, 258, 147,
     127, 142, 153, 165, 143, 150, 176, 154, 151, 177, 155, 157,
     197, 171, 173, 180, 158, 179, 181, 159, 185, 225, 175, 182,
     212, 186, 183, 213, 187, 189, 229, 207, 214, 240, 190, 215,
     241, 191, 221, 303]
  , [     235, 237, 244, 222, 243, 245, 223, 249, 335, 239, 246, 318,
     250, 247, 319, 251, 253, 363, 365, 372, 350, 254, 373, 351,
     255, 387, 367, 374, 393, 378, 375, 390, 379, 381, 391, 417,
     395, 397, 382, 559, 403, 383, 398, 409, 421, 399, 406, 432,
     410, 407, 433, 411, 413, 453, 427, 429, 436, 414, 435, 437,
     415, 441, 481, 431]
  , [     438, 468, 442, 439, 469, 443, 445, 485, 463, 470, 496, 446,
     471, 497, 447, 477, 659, 491, 493, 500, 478, 499, 501, 479,
     505, 663, 495, 502, 669, 506, 503, 685, 507, 509, 691, 693,
     671, 697, 510, 687, 694, 511, 698, 695, 725, 699, 701, 741,
     719, 726, 752, 702, 727, 753, 703, 733, 815, 747, 749, 756,
     734, 755, 757, 735]
  , [     761, 847, 751, 758, 830, 762, 759, 831, 763, 765, 875, 877,
     884, 862, 766, 885, 863, 767, 899, 879, 886, 905, 890, 887,
     902, 891, 893, 903, 929, 907, 909, 894, 2145, 915, 895, 910,
     921, 933, 911, 918, 944, 922, 919, 945, 923, 925, 965, 939,
     941, 948, 926, 947, 949, 927, 953, 993, 943, 950, 980, 954,
     951, 981, 955, 957]
  , [     997, 975, 982, 1008, 958, 983, 1009, 959, 989, 1182, 1003, 1005,
     1012, 990, 1011, 1013, 991, 1017, 1210, 1007, 1014, 1211, 1018, 1015,
     1231, 1019, 1021, 1214, 1239, 1265, 1215, 1022, 1327, 1259, 1023, 1268,
     1246, 1267, 1269, 1247, 1273, 1359, 1263, 1270, 1342, 1274, 1271, 1343,
     1275, 1277, 1387, 1389, 1396, 1374, 1278, 1397, 1375, 1279, 1411, 1391,
     1398, 1417, 1402, 1399]
  , [     1414, 1403, 1405, 1415, 1441, 1419, 1421, 1406, 1583, 1427, 1407, 1422,
     1433, 1445, 1423, 1430, 1456, 1434, 1431, 1457, 1435, 1437, 1477, 1451,
     1453, 1460, 1438, 1459, 1461, 1439, 1465, 1505, 1455, 1462, 1492, 1466,
     1463, 1493, 1467, 1469, 1509, 1487, 1494, 1520, 1470, 1495, 1521, 1471,
     1501, 1683, 1515, 1517, 1524, 1502, 1523, 1525, 1503, 1529, 1687, 1519,
     1526, 1693, 1530, 1527]
  , [     1709, 1531, 1533, 1715, 1717, 1695, 1721, 1534, 1711, 1718, 1535, 1722,
     1719, 1749, 1723, 1725, 1765, 1743, 1750, 1776, 1726, 1751, 1777, 1727,
     1757, 1839, 1771, 1773, 1780, 1758, 1779, 1781, 1759, 1785, 1871, 1775,
     1782, 1854, 1786, 1783, 1855, 1787, 1789, 1899, 1901, 1908, 1886, 1790,
     1909, 1887, 1791, 1923, 1903, 1910, 1929, 1914, 1911, 1926, 1915, 1917,
     1927, 1953, 1931, 1933]
  , [     1918, 2814, 1939, 1919, 1934, 1945, 1957, 1935, 1942, 1968, 1946, 1943,
     1969, 1947, 1949, 1989, 1963, 1965, 1972, 1950, 1971, 1973, 1951, 1977,
     2017, 1967, 1974, 2004, 1978, 1975, 2005, 1979, 1981, 2021, 1999, 2006,
     2032, 1982, 2007, 2033, 1983, 2013, 3041, 2027, 2029, 2036, 2014, 2035,
     2037, 2015, 2041, 3045, 2031, 2038, 3056, 2042, 2039, 3057, 2043, 2045,
     3230, 3051, 3053, 3060]
  , [     2046, 3059, 3061, 2047, 3065, 3258, 3055, 3062, 3259, 3066, 3063, 3279,
     3067, 3069, 3262, 3287, 3313, 3263, 3070, 3375, 3307, 3071, 3316, 3294,
     3315, 3317, 3295, 3321, 3407, 3311, 3318, 3390, 3322, 3319, 3391, 3323,
     3325, 3435, 3437, 3444, 3422, 3326, 3445, 3423, 3327, 3459, 3439, 3446,
     3465, 3450, 3447, 3462, 3451, 3453, 3463, 3489, 3467, 3469, 3454, 3631,
     3475, 3455, 3470, 3481]
  , [     3493, 3471, 3478, 3504, 3482, 3479, 3505, 3483, 3485, 3525, 3499, 3501,
     3508, 3486, 3507, 3509, 3487, 3513, 3553, 3503, 3510, 3540, 3514, 3511,
     3541, 3515, 3517, 3557, 3535, 3542, 3568, 3518, 3543, 3569, 3519, 3549,
     3731, 3563, 3565, 3572, 3550, 3571, 3573, 3551, 3577, 3735, 3567, 3574,
     3741, 3578, 3575, 3757, 3579, 3581, 3763, 3765, 3743, 3769, 3582, 3759,
     3766, 3583, 3770, 3767]
  , [     3797, 3771, 3773, 3813, 3791, 3798, 3824, 3774, 3799, 3825, 3775, 3805,
     3887, 3819, 3821, 3828, 3806, 3827, 3829, 3807, 3833, 3919, 3823, 3830,
     3902, 3834, 3831, 3903, 3835, 3837, 3947, 3949, 3956, 3934, 3838, 3957,
     3935, 3839, 3971, 3951, 3958, 3977, 3962, 3959, 3974, 3963, 3965, 3975,
     4001, 3979, 3981, 3966]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 692,
    maskSum lsU (getMask i) = i + 67 := by decide

theorem M_ok : ∀ i ∈ Finset.range 692,
    maskSum lsU (getMask i) = i + 67 := by
  intro i hi
  have hi' : i < 692 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 67 ≤ n → n ≤ 758 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 67), ?_⟩
  have h := M_ok (n - 67) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 67 ≤ n → n + 67 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 67 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 67 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (67 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111518
