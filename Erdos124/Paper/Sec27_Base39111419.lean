import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 14, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 14, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `603` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·106 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111419

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 14, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 106

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (14, 2), (3, 5), (19, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (14, 3), (3, 8), (9, 4),
   (19, 3), (11, 4), (3, 9), (14, 4), (3, 10),
   (9, 5), (19, 4), (11, 5), (3, 11), (3, 12),
   (9, 6), (14, 5), (3, 13), (11, 6), (19, 5),
   (3, 14), (9, 7), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 708 + 106 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     152, 147, 192, 153, 142, 168, 163, 143, 169, 154, 151, 177,
     155, 200, 170, 167, 201, 171, 158, 184, 179, 159, 185, 174,
     225, 203, 175, 216, 186, 183, 217, 187, 232, 227, 207, 233,
     218, 190, 241, 219, 191, 234, 231, 537, 235, 222, 248, 243,
     223, 249, 238, 561, 539, 239, 554, 250, 247, 555, 251, 385,
     563, 543, 569, 558]
  , [     254, 386, 559, 255, 387, 567, 393, 571, 616, 401, 390, 416,
     394, 391, 417, 395, 575, 408, 403, 448, 409, 398, 424, 419,
     399, 425, 410, 407, 433, 411, 456, 426, 423, 457, 427, 414,
     440, 435, 415, 441, 430, 481, 459, 431, 472, 442, 439, 473,
     443, 488, 483, 463, 489, 474, 446, 497, 475, 447, 490, 487,
     665, 491, 478, 504]
  , [     499, 479, 505, 494, 689, 667, 495, 682, 506, 503, 683, 507,
     696, 691, 671, 697, 686, 510, 715, 687, 511, 698, 695, 729,
     699, 744, 739, 719, 745, 730, 702, 753, 731, 703, 746, 743,
     1145, 747, 734, 760, 755, 735, 761, 750, 2071, 1147, 751, 2120,
     762, 759, 2121, 763, 897, 2104, 1151, 1155, 2105, 766, 898, 2123,
     767, 899, 1184, 905]
  , [     1159, 1185, 913, 902, 928, 906, 903, 929, 907, 1192, 920, 915,
     960, 921, 910, 936, 931, 911, 937, 922, 919, 945, 923, 968,
     938, 935, 969, 939, 926, 952, 947, 927, 953, 942, 993, 971,
     943, 984, 954, 951, 985, 955, 1000, 995, 975, 1001, 986, 958,
     1009, 987, 959, 1002, 999, 1273, 1003, 990, 1016, 1011, 991, 1017,
     1006, 1579, 1275, 1007]
  , [     1587, 1018, 1015, 1582, 1019, 1410, 1583, 1279, 1411, 1591, 1022, 1595,
     1640, 1023, 1414, 1440, 1418, 1415, 1441, 1419, 1599, 1432, 1427, 1472,
     1433, 1422, 1448, 1443, 1423, 1449, 1434, 1431, 1457, 1435, 1480, 1450,
     1447, 1481, 1451, 1438, 1464, 1459, 1439, 1465, 1454, 1505, 1483, 1455,
     1496, 1466, 1463, 1497, 1467, 1512, 1507, 1487, 1513, 1498, 1470, 1521,
     1499, 1471, 1514, 1511]
  , [     1689, 1515, 1502, 1528, 1523, 1503, 1529, 1518, 1713, 1691, 1519, 1706,
     1530, 1527, 1707, 1531, 1720, 1715, 1695, 1721, 1710, 1534, 1739, 1711,
     1535, 1722, 1719, 1753, 1723, 1768, 1763, 1743, 1769, 1754, 1726, 1777,
     1755, 1727, 1770, 1767, 2522, 1771, 1758, 1784, 1779, 1759, 1785, 1774,
     2539, 2526, 1775, 2547, 1786, 1783, 2542, 1787, 1921, 2543, 2730, 2554,
     2551, 1790, 1922, 2744]
  , [     1791, 1923, 2745, 1929, 2558, 2763, 1937, 1926, 1952, 1930, 1927, 1953,
     1931, 2787, 1944, 1939, 1984, 1945, 1934, 1960, 1955, 1935, 1961, 1946,
     1943, 1969, 1947, 1992, 1962, 1959, 1993, 1963, 1950, 1976, 1971, 1951,
     1977, 1966, 2017, 1995, 1967, 2008, 1978, 1975, 2009, 1979, 2024, 2019,
     1999, 2025, 2010, 1982, 2033, 2011, 1983, 2026, 2023, 2951, 2027, 2014,
     2040, 2035, 2015, 2041]
  , [     2030, 2958, 2984, 2031, 2959, 2042, 2039, 2967, 2043, 2971, 3016, 2986,
     2983, 3017, 2046, 2974, 3000, 2047, 2975, 3001, 2990, 3041, 3019, 2991,
     3032, 3002, 2999, 3033, 3003, 3048, 3043, 3023, 3049, 3034, 3006, 3057,
     3035, 3007, 3050, 3047, 3321, 3051, 3038, 3064, 3059, 3039, 3065, 3054,
     3627, 3323, 3055, 3635, 3066, 3063, 3630, 3067, 3458, 3631, 3327, 3459,
     3639, 3070, 3643, 3688]
  , [     3071, 3462, 3488, 3466, 3463, 3489, 3467, 3647, 3480, 3475, 3520, 3481,
     3470, 3496, 3491, 3471, 3497, 3482, 3479, 3505, 3483, 3528, 3498, 3495,
     3529, 3499, 3486, 3512, 3507, 3487, 3513, 3502, 3553, 3531, 3503, 3544,
     3514, 3511, 3545, 3515, 3560, 3555, 3535, 3561, 3546, 3518, 3569, 3547,
     3519, 3562, 3559, 3737, 3563, 3550, 3576, 3571, 3551, 3577, 3566, 3761,
     3739, 3567, 3754, 3578]
  , [     3575, 3755, 3579, 3768, 3763, 3743, 3769, 3758, 3582, 3787, 3759, 3583,
     3770, 3767, 3801, 3771, 3816, 3811, 3791, 3817, 3802, 3774, 3825, 3803,
     3775, 3818, 3815]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 603,
    maskSum lsU (getMask i) = i + 106 := by decide

theorem M_ok : ∀ i ∈ Finset.range 603,
    maskSum lsU (getMask i) = i + 106 := by
  intro i hi
  have hi' : i < 603 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 106 ≤ n → n ≤ 708 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 106), ?_⟩
  have h := M_ok (n - 106) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 106 ≤ n → n + 106 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 106 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 106 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (106 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111419
