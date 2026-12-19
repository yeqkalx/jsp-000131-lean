import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `727` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·228 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 228

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (15, 1), (4, 2),
   (16, 1), (6, 2), (4, 3), (8, 2), (6, 3),
   (15, 2), (4, 4), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (15, 1), (4, 2),
   (16, 1), (6, 2), (4, 3), (8, 2), (6, 3),
   (15, 2), (4, 4), (16, 2), (8, 3), (4, 5),
   (6, 4), (15, 3), (4, 6), (8, 4), (16, 3),
   (6, 5), (4, 7), (8, 5), (6, 6), (15, 4),
   (4, 8), (16, 4), (4, 9), (8, 6), (6, 7),
   (15, 5), (4, 10), (16, 5), (6, 8), (8, 7),
   (4, 11), (6, 9), (15, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 954 + 228 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     517, 511, 518, 520, 528, 1028, 519, 521, 529, 522, 530, 524,
     532, 523, 531, 525, 533, 526, 534, 536, 560, 527, 535, 537,
     561, 538, 562, 540, 564, 539, 563, 541, 565, 542, 566, 568,
     581, 543, 567, 569, 592, 570, 583, 572, 593, 571, 594, 573,
     596, 574, 595, 589, 597, 575, 598, 600, 624, 591, 599, 601,
     625, 602, 626, 604]
  , [     628, 603, 627, 605, 629, 606, 630, 632, 657, 607, 631, 633,
     660, 634, 659, 636, 661, 635, 662, 637, 688, 638, 663, 665,
     689, 639, 690, 668, 692, 667, 691, 669, 693, 670, 694, 696,
     709, 671, 695, 697, 720, 698, 711, 700, 721, 699, 722, 701,
     724, 702, 723, 717, 725, 703, 726, 728, 752, 719, 727, 729,
     753, 730, 754, 732]
  , [     756, 731, 755, 733, 757, 734, 758, 760, 913, 735, 759, 761,
     916, 762, 915, 764, 917, 763, 918, 765, 944, 766, 919, 921,
     945, 767, 946, 924, 948, 923, 947, 925, 949, 926, 950, 952,
     965, 927, 951, 953, 976, 954, 967, 956, 977, 955, 978, 957,
     980, 958, 979, 973, 981, 959, 982, 984, 1008, 975, 983, 985,
     1009, 986, 1010, 988]
  , [     1012, 987, 1011, 989, 1013, 990, 1014, 1016, 1500, 991, 1015, 1017,
     1501, 1018, 1502, 1020, 1528, 1019, 1503, 1021, 1529, 1022, 1530, 2493,
     1532, 1023, 1531, 1538, 1533, 1540, 1534, 1539, 2544, 1541, 1535, 1542,
     1544, 1552, 2546, 1543, 1545, 1553, 1546, 1554, 1548, 1556, 1547, 1555,
     1549, 1557, 1550, 1558, 1560, 1584, 1551, 1559, 1561, 1585, 1562, 1586,
     1564, 1588, 1563, 1587]
  , [     1565, 1589, 1566, 1590, 1592, 1605, 1567, 1591, 1593, 1616, 1594, 1607,
     1596, 1617, 1595, 1618, 1597, 1620, 1598, 1619, 1613, 1621, 1599, 1622,
     1624, 1648, 1615, 1623, 1625, 1649, 1626, 1650, 1628, 1652, 1627, 1651,
     1629, 1653, 1630, 1654, 1656, 1681, 1631, 1655, 1657, 1684, 1658, 1683,
     1660, 1685, 1659, 1686, 1661, 1712, 1662, 1687, 1689, 1713, 1663, 1714,
     1692, 1716, 1691, 1715]
  , [     1693, 1717, 1694, 1718, 1720, 1733, 1695, 1719, 1721, 1744, 1722, 1735,
     1724, 1745, 1723, 1746, 1725, 1748, 1726, 1747, 1741, 1749, 1727, 1750,
     1752, 1776, 1743, 1751, 1753, 1777, 1754, 1778, 1756, 1780, 1755, 1779,
     1757, 1781, 1758, 1782, 1784, 1937, 1759, 1783, 1785, 1940, 1786, 1939,
     1788, 1941, 1787, 1942, 1789, 1968, 1790, 1943, 1945, 1969, 1791, 1970,
     1948, 1972, 1947, 1971]
  , [     1949, 1973, 1950, 1974, 1976, 1989, 1951, 1975, 1977, 2000, 1978, 1991,
     1980, 2001, 1979, 2002, 1981, 2004, 1982, 2003, 1997, 2005, 1983, 2006,
     2008, 2032, 1999, 2007, 2009, 2033, 2010, 2034, 2012, 2036, 2011, 2035,
     2013, 2037, 2014, 2038, 2040, 3002, 2015, 2039, 2041, 3003, 2042, 3005,
     2044, 3006, 2043, 3021, 2045, 3007, 2046, 3032, 3056, 3023, 2047, 3033,
     3057, 3034, 3058, 3036]
  , [     3060, 3035, 3059, 3037, 3061, 3038, 3062, 3064, 3548, 3039, 3063, 3065,
     3549, 3066, 3550, 3068, 3576, 3067, 3551, 3069, 3577, 3070, 3578, 6589,
     3580, 3071, 3579, 3586, 3581, 3588, 3582, 3587, 6640, 3589, 3583, 3590,
     3592, 3600, 6642, 3591, 3593, 3601, 3594, 3602, 3596, 3604, 3595, 3603,
     3597, 3605, 3598, 3606, 3608, 3632, 3599, 3607, 3609, 3633, 3610, 3634,
     3612, 3636, 3611, 3635]
  , [     3613, 3637, 3614, 3638, 3640, 3653, 3615, 3639, 3641, 3664, 3642, 3655,
     3644, 3665, 3643, 3666, 3645, 3668, 3646, 3667, 3661, 3669, 3647, 3670,
     3672, 3696, 3663, 3671, 3673, 3697, 3674, 3698, 3676, 3700, 3675, 3699,
     3677, 3701, 3678, 3702, 3704, 3729, 3679, 3703, 3705, 3732, 3706, 3731,
     3708, 3733, 3707, 3734, 3709, 3760, 3710, 3735, 3737, 3761, 3711, 3762,
     3740, 3764, 3739, 3763]
  , [     3741, 3765, 3742, 3766, 3768, 3781, 3743, 3767, 3769, 3792, 3770, 3783,
     3772, 3793, 3771, 3794, 3773, 3796, 3774, 3795, 3789, 3797, 3775, 3798,
     3800, 3824, 3791, 3799, 3801, 3825, 3802, 3826, 3804, 3828, 3803, 3827,
     3805, 3829, 3806, 3830, 3832, 3985, 3807, 3831, 3833, 3988, 3834, 3987,
     3836, 3989, 3835, 3990, 3837, 4016, 3838, 3991, 3993, 4017, 3839, 4018,
     3996, 4020, 3995, 4019]
  , [     3997, 4021, 3998, 4022, 4024, 4037, 3999, 4023, 4025, 4048, 4026, 4039,
     4028, 4049, 4027, 4050, 4029, 4052, 4030, 4051, 4045, 4053, 4031, 4054,
     4056, 4080, 4047, 4055, 4057, 4081, 4058, 4082, 4060, 4084, 4059, 4083,
     4061, 4085, 4062, 4086, 4088, 7098, 4063, 4087, 4089, 7099, 4090, 7101,
     4092, 7102, 4091, 7117, 4093, 7103, 4094, 7128, 7152, 7119, 4095, 7129,
     7153, 7130, 7154, 7132]
  , [     7156, 7131, 7155, 7133, 7157, 7134, 7158, 7160, 7644, 7135, 7159, 7161,
     7645, 7162, 7646, 7164, 7672, 7163, 7647, 7165, 7673, 7166, 7674]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 727,
    maskSum lsU (getMask i) = i + 228 := by decide

theorem M_ok : ∀ i ∈ Finset.range 727,
    maskSum lsU (getMask i) = i + 228 := by
  intro i hi
  have hi' : i < 727 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 228 ≤ n → n ≤ 954 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 228), ?_⟩
  have h := M_ok (n - 228) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 228 ≤ n → n + 228 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 228 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 228 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (228 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681516
