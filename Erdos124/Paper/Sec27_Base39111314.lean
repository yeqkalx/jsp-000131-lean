import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `533` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·101 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 101

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (14, 2), (3, 5), (3, 6), (9, 3),
   (11, 3), (3, 7), (13, 3), (14, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (13, 4), (14, 4),
   (3, 10), (9, 5), (11, 5), (3, 11), (13, 5),
   (3, 12), (9, 6), (14, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (13, 6), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 633 + 101 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     138, 135, 146, 139, 152, 147, 163, 153, 169, 142, 177, 150,
     143, 154, 151, 167, 155, 171, 184, 179, 208, 185, 158, 174,
     225, 159, 175, 186, 183, 210, 187, 216, 211, 227, 217, 233,
     190, 241, 214, 191, 218, 215, 231, 219, 235, 248, 243, 537,
     249, 222, 238, 534, 223, 239, 250, 247, 539, 251, 568, 563,
     592, 384, 542, 254]
  , [     385, 543, 255, 570, 567, 594, 386, 600, 392, 387, 400, 393,
     574, 401, 417, 390, 602, 394, 391, 402, 395, 408, 403, 419,
     409, 425, 398, 433, 406, 399, 410, 407, 423, 411, 427, 440,
     435, 464, 441, 414, 430, 481, 415, 431, 442, 439, 466, 443,
     472, 467, 483, 473, 489, 446, 497, 470, 447, 474, 471, 487,
     475, 491, 504, 499]
  , [     665, 505, 478, 494, 662, 479, 495, 506, 503, 667, 507, 696,
     691, 720, 697, 670, 510, 737, 671, 511, 698, 695, 722, 699,
     728, 723, 739, 729, 745, 702, 753, 726, 703, 730, 727, 743,
     731, 747, 760, 755, 2159, 761, 734, 750, 1163, 735, 751, 762,
     759, 1193, 763, 1201, 1174, 1167, 896, 1175, 766, 897, 1195, 767,
     1203, 1232, 1209, 898]
  , [     1198, 904, 899, 912, 905, 1207, 913, 929, 902, 1235, 906, 903,
     914, 907, 920, 915, 931, 921, 937, 910, 945, 918, 911, 922,
     919, 935, 923, 939, 952, 947, 976, 953, 926, 942, 993, 927,
     943, 954, 951, 978, 955, 984, 979, 995, 985, 1001, 958, 1009,
     982, 959, 986, 983, 999, 987, 1003, 1016, 1011, 1626, 1017, 990,
     1006, 1419, 991, 1007]
  , [     1018, 1015, 1449, 1019, 1457, 1430, 1423, 1434, 1431, 1022, 1435, 1451,
     1023, 1459, 1488, 1465, 1438, 1454, 1505, 1439, 1455, 1466, 1463, 1490,
     1467, 1496, 1491, 1507, 1497, 1513, 1470, 1521, 1494, 1471, 1498, 1495,
     1511, 1499, 1515, 1528, 1523, 1689, 1529, 1502, 1518, 1686, 1503, 1519,
     1530, 1527, 1691, 1531, 1720, 1715, 1744, 1721, 1694, 1534, 1761, 1695,
     1535, 1722, 1719, 1746]
  , [     1723, 1752, 1747, 1763, 1753, 1769, 1726, 1777, 1750, 1727, 1754, 1751,
     1767, 1755, 1771, 1784, 1779, 2768, 1785, 1758, 1774, 2785, 1759, 1775,
     1786, 1783, 2770, 1787, 2776, 2771, 2787, 1920, 2793, 1790, 1921, 2774,
     1791, 2778, 2775, 2791, 1922, 2795, 1928, 1923, 1936, 1929, 2782, 1937,
     1953, 1926, 2799, 1930, 1927, 1938, 1931, 1944, 1939, 1955, 1945, 1961,
     1934, 1969, 1942, 1935]
  , [     1946, 1943, 1959, 1947, 1963, 1976, 1971, 2000, 1977, 1950, 1966, 2017,
     1951, 1967, 1978, 1975, 2002, 1979, 2008, 2003, 2019, 2009, 2025, 1982,
     2033, 2006, 1983, 2010, 2007, 2023, 2011, 2027, 2040, 2035, 3024, 2041,
     2014, 2030, 3041, 2015, 2031, 2042, 2039, 3026, 2043, 3032, 3027, 3043,
     3033, 3049, 2046, 3057, 3030, 2047, 3034, 3031, 3047, 3035, 3051, 3064,
     3059, 3674, 3065, 3038]
  , [     3054, 3467, 3039, 3055, 3066, 3063, 3497, 3067, 3505, 3478, 3471, 3482,
     3479, 3070, 3483, 3499, 3071, 3507, 3536, 3513, 3486, 3502, 3553, 3487,
     3503, 3514, 3511, 3538, 3515, 3544, 3539, 3555, 3545, 3561, 3518, 3569,
     3542, 3519, 3546, 3543, 3559, 3547, 3563, 3576, 3571, 3737, 3577, 3550,
     3566, 3734, 3551, 3567, 3578, 3575, 3739, 3579, 3768, 3763, 3792, 3769,
     3742, 3582, 3809, 3743]
  , [     3583, 3770, 3767, 3794, 3771, 3800, 3795, 3811, 3801, 3817, 3774, 3825,
     3798, 3775, 3802, 3799, 3815, 3803, 3819, 3832, 3827]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 533,
    maskSum lsU (getMask i) = i + 101 := by decide

theorem M_ok : ∀ i ∈ Finset.range 533,
    maskSum lsU (getMask i) = i + 101 := by
  intro i hi
  have hi' : i < 533 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 101 ≤ n → n ≤ 633 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 101), ?_⟩
  have h := M_ok (n - 101) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 101 ≤ n → n + 101 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 101 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 101 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (101 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111314
