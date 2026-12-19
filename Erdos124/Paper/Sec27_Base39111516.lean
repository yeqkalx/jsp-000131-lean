import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `634` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·104 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 104

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (15, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (15, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (15, 2), (3, 5), (16, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (15, 3), (16, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (15, 4), (3, 10),
   (9, 5), (16, 4), (11, 5), (3, 11), (3, 12),
   (9, 6), (15, 5), (16, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 737 + 104 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 146, 162, 152, 147, 163, 142, 169, 176, 143, 150, 166,
     154, 151, 167, 155, 171, 178, 201, 184, 179, 158, 174, 225,
     159, 175, 182, 203, 186, 183, 216, 187, 227, 206, 233, 240,
     207, 190, 230, 218, 191, 231, 219, 235, 242, 547, 248, 243,
     222, 238, 534, 223, 239, 246, 551, 250, 247, 562, 251, 568,
     563, 385, 558, 609]
  , [     254, 559, 566, 255, 570, 392, 387, 571, 393, 400, 416, 624,
     390, 417, 394, 391, 575, 395, 402, 418, 408, 403, 419, 398,
     425, 432, 399, 406, 422, 410, 407, 423, 411, 427, 434, 457,
     440, 435, 414, 430, 481, 415, 431, 438, 459, 442, 439, 472,
     443, 483, 462, 489, 496, 463, 446, 486, 474, 447, 487, 475,
     491, 498, 675, 504]
  , [     499, 478, 494, 662, 479, 495, 502, 679, 506, 503, 690, 507,
     696, 691, 670, 686, 737, 510, 687, 694, 511, 698, 695, 728,
     699, 739, 718, 745, 752, 719, 702, 742, 730, 703, 743, 731,
     747, 754, 1070, 760, 755, 734, 750, 1099, 735, 751, 758, 1083,
     762, 759, 1129, 763, 1103, 1086, 897, 1114, 1087, 766, 1115, 1131,
     767, 2123, 904, 899]
  , [     1118, 905, 912, 928, 1135, 902, 929, 906, 903, 2138, 907, 914,
     930, 920, 915, 931, 910, 937, 944, 911, 918, 934, 922, 919,
     935, 923, 939, 946, 969, 952, 947, 926, 942, 993, 927, 943,
     950, 971, 954, 951, 984, 955, 995, 974, 1001, 1008, 975, 958,
     998, 986, 959, 999, 987, 1003, 1010, 1198, 1016, 1011, 990, 1006,
     1227, 991, 1007, 1014]
  , [     1211, 1018, 1015, 1257, 1019, 1231, 1214, 1254, 1242, 1215, 1022, 1243,
     1259, 1023, 1571, 1272, 1267, 1246, 1262, 1558, 1247, 1263, 1270, 1575,
     1274, 1271, 1586, 1275, 1592, 1587, 1409, 1582, 1633, 1278, 1583, 1590,
     1279, 1594, 1416, 1411, 1595, 1417, 1424, 1440, 1648, 1414, 1441, 1418,
     1415, 1599, 1419, 1426, 1442, 1432, 1427, 1443, 1422, 1449, 1456, 1423,
     1430, 1446, 1434, 1431]
  , [     1447, 1435, 1451, 1458, 1481, 1464, 1459, 1438, 1454, 1505, 1439, 1455,
     1462, 1483, 1466, 1463, 1496, 1467, 1507, 1486, 1513, 1520, 1487, 1470,
     1510, 1498, 1471, 1511, 1499, 1515, 1522, 1699, 1528, 1523, 1502, 1518,
     1686, 1503, 1519, 1526, 1703, 1530, 1527, 1714, 1531, 1720, 1715, 1694,
     1710, 1761, 1534, 1711, 1718, 1535, 1722, 1719, 1752, 1723, 1763, 1742,
     1769, 1776, 1743, 1726]
  , [     1766, 1754, 1727, 1767, 1755, 1771, 1778, 2559, 1784, 1779, 1758, 1774,
     2787, 1759, 1775, 1782, 2767, 1786, 1783, 2778, 1787, 2791, 2779, 1921,
     2802, 3118, 1790, 2803, 2782, 1791, 3147, 1928, 1923, 2806, 1929, 1936,
     1952, 3177, 1926, 1953, 1930, 1927, 3162, 1931, 1938, 1954, 1944, 1939,
     1955, 1934, 1961, 1968, 1935, 1942, 1958, 1946, 1943, 1959, 1947, 1963,
     1970, 1993, 1976, 1971]
  , [     1950, 1966, 2017, 1951, 1967, 1974, 1995, 1978, 1975, 2008, 1979, 2019,
     1998, 2025, 2032, 1999, 1982, 2022, 2010, 1983, 2023, 2011, 2027, 2034,
     3019, 2040, 2035, 2014, 2030, 3043, 2015, 2031, 2038, 3023, 2042, 2039,
     3034, 2043, 3047, 3035, 3051, 3058, 3246, 2046, 3059, 3038, 2047, 3275,
     3039, 3055, 3062, 3259, 3066, 3063, 3305, 3067, 3279, 3262, 3302, 3290,
     3263, 3070, 3291, 3307]
  , [     3071, 3619, 3320, 3315, 3294, 3310, 3606, 3295, 3311, 3318, 3623, 3322,
     3319, 3634, 3323, 3640, 3635, 3457, 3630, 3681, 3326, 3631, 3638, 3327,
     3642, 3464, 3459, 3643, 3465, 3472, 3488, 3696, 3462, 3489, 3466, 3463,
     3647, 3467, 3474, 3490, 3480, 3475, 3491, 3470, 3497, 3504, 3471, 3478,
     3494, 3482, 3479, 3495, 3483, 3499, 3506, 3529, 3512, 3507, 3486, 3502,
     3553, 3487, 3503, 3510]
  , [     3531, 3514, 3511, 3544, 3515, 3555, 3534, 3561, 3568, 3535, 3518, 3558,
     3546, 3519, 3559, 3547, 3563, 3570, 3747, 3576, 3571, 3550, 3566, 3734,
     3551, 3567, 3574, 3751, 3578, 3575, 3762, 3579, 3768, 3763, 3742, 3758,
     3809, 3582, 3759, 3766, 3583, 3770, 3767, 3800, 3771, 3811, 3790, 3817,
     3824, 3791, 3774, 3814, 3802, 3775, 3815, 3803, 3819, 3826]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 634,
    maskSum lsU (getMask i) = i + 104 := by decide

theorem M_ok : ∀ i ∈ Finset.range 634,
    maskSum lsU (getMask i) = i + 104 := by
  intro i hi
  have hi' : i < 634 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 104 ≤ n → n ≤ 737 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 104), ?_⟩
  have h := M_ok (n - 104) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 104 ≤ n → n + 104 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 104 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 104 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (104 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111516
