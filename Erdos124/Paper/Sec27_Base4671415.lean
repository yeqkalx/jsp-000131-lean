import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `687` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·209 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4671415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 209

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (14, 1), (15, 1),
   (4, 2), (6, 2), (7, 2), (4, 3), (14, 2),
   (6, 3), (15, 2), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (14, 1), (15, 1),
   (4, 2), (6, 2), (7, 2), (4, 3), (14, 2),
   (6, 3), (15, 2), (4, 4), (7, 3), (4, 5),
   (6, 4), (7, 4), (14, 3), (15, 3), (4, 6),
   (6, 5), (4, 7), (7, 5), (14, 4), (6, 6),
   (15, 4), (4, 8), (7, 6), (4, 9), (6, 7),
   (14, 5), (15, 5), (7, 7), (4, 10), (6, 8),
   (4, 11), (7, 8), (14, 6), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 895 + 209 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     518, 520, 511, 544, 519, 521, 529, 522, 524, 532, 548, 523,
     525, 533, 526, 534, 536, 552, 527, 535, 537, 553, 538, 540,
     556, 564, 539, 541, 557, 542, 558, 566, 568, 543, 559, 567,
     569, 584, 570, 572, 583, 585, 571, 573, 588, 574, 612, 587,
     589, 575, 590, 598, 600, 616, 591, 599, 601, 617, 602, 604,
     620, 628, 603, 605]
  , [     621, 606, 622, 630, 632, 607, 623, 631, 633, 684, 634, 636,
     669, 685, 635, 637, 694, 638, 671, 687, 695, 639, 712, 698,
     700, 711, 713, 699, 701, 716, 702, 740, 715, 717, 703, 718,
     726, 728, 744, 719, 727, 729, 745, 730, 732, 748, 756, 731,
     733, 749, 734, 750, 758, 760, 735, 751, 759, 761, 858, 762,
     764, 884, 859, 763]
  , [     765, 862, 766, 886, 888, 863, 767, 887, 889, 940, 890, 892,
     925, 941, 891, 893, 950, 894, 927, 943, 951, 895, 968, 954,
     956, 967, 969, 955, 957, 972, 958, 996, 971, 973, 959, 974,
     982, 984, 1000, 975, 983, 985, 1001, 986, 988, 1004, 1012, 987,
     989, 1005, 990, 1006, 1014, 1016, 991, 1007, 1015, 1017, 1512, 1018,
     1020, 1497, 1513, 1019]
  , [     1021, 1516, 1022, 1499, 1501, 1517, 1023, 1518, 1526, 1528, 1503, 1519,
     1527, 1529, 2541, 1530, 1532, 1538, 1540, 1531, 1533, 1539, 1534, 4539,
     1542, 1544, 1535, 1568, 1543, 1545, 1553, 1546, 1548, 1556, 1572, 1547,
     1549, 1557, 1550, 1558, 1560, 1576, 1551, 1559, 1561, 1577, 1562, 1564,
     1580, 1588, 1563, 1565, 1581, 1566, 1582, 1590, 1592, 1567, 1583, 1591,
     1593, 1608, 1594, 1596]
  , [     1607, 1609, 1595, 1597, 1612, 1598, 1636, 1611, 1613, 1599, 1614, 1622,
     1624, 1640, 1615, 1623, 1625, 1641, 1626, 1628, 1644, 1652, 1627, 1629,
     1645, 1630, 1646, 1654, 1656, 1631, 1647, 1655, 1657, 1708, 1658, 1660,
     1693, 1709, 1659, 1661, 1718, 1662, 1695, 1711, 1719, 1663, 1736, 1722,
     1724, 1735, 1737, 1723, 1725, 1740, 1726, 1764, 1739, 1741, 1727, 1742,
     1750, 1752, 1768, 1743]
  , [     1751, 1753, 1769, 1754, 1756, 1772, 1780, 1755, 1757, 1773, 1758, 1774,
     1782, 1784, 1759, 1775, 1783, 1785, 1882, 1786, 1788, 1908, 1883, 1787,
     1789, 1886, 1790, 1910, 1912, 1887, 1791, 1911, 1913, 1964, 1914, 1916,
     1949, 1965, 1915, 1917, 1974, 1918, 1951, 1967, 1975, 1919, 1992, 1978,
     1980, 1991, 1993, 1979, 1981, 1996, 1982, 2020, 1995, 1997, 1983, 1998,
     2006, 2008, 2024, 1999]
  , [     2007, 2009, 2025, 2010, 2012, 2028, 2036, 2011, 2013, 2029, 2014, 2030,
     2038, 2040, 2015, 2031, 2039, 2041, 3053, 2042, 2044, 3062, 3064, 2043,
     2045, 3063, 2046, 3560, 3066, 3068, 2047, 3561, 3067, 3069, 3564, 3070,
     3547, 3549, 3565, 3071, 3566, 3574, 3576, 3551, 3567, 3575, 3577, 5083,
     3578, 3580, 3586, 3588, 3579, 3581, 3587, 3582, 5111, 3590, 3592, 3583,
     3616, 3591, 3593, 3601]
  , [     3594, 3596, 3604, 3620, 3595, 3597, 3605, 3598, 3606, 3608, 3624, 3599,
     3607, 3609, 3625, 3610, 3612, 3628, 3636, 3611, 3613, 3629, 3614, 3630,
     3638, 3640, 3615, 3631, 3639, 3641, 3656, 3642, 3644, 3655, 3657, 3643,
     3645, 3660, 3646, 3684, 3659, 3661, 3647, 3662, 3670, 3672, 3688, 3663,
     3671, 3673, 3689, 3674, 3676, 3692, 3700, 3675, 3677, 3693, 3678, 3694,
     3702, 3704, 3679, 3695]
  , [     3703, 3705, 3756, 3706, 3708, 3741, 3757, 3707, 3709, 3766, 3710, 3743,
     3759, 3767, 3711, 3784, 3770, 3772, 3783, 3785, 3771, 3773, 3788, 3774,
     3812, 3787, 3789, 3775, 3790, 3798, 3800, 3816, 3791, 3799, 3801, 3817,
     3802, 3804, 3820, 3828, 3803, 3805, 3821, 3806, 3822, 3830, 3832, 3807,
     3823, 3831, 3833, 3930, 3834, 3836, 3956, 3931, 3835, 3837, 3934, 3838,
     3958, 3960, 3935, 3839]
  , [     3959, 3961, 4012, 3962, 3964, 3997, 4013, 3963, 3965, 4022, 3966, 3999,
     4015, 4023, 3967, 4040, 4026, 4028, 4039, 4041, 4027, 4029, 4044, 4030,
     4068, 4043, 4045, 4031, 4046, 4054, 4056, 4072, 4047, 4055, 4057, 4073,
     4058, 4060, 4076, 4084, 4059, 4061, 4077, 4062, 4078, 4086, 4088, 4063,
     4079, 4087, 4089, 6075, 4090, 4092, 6078, 6116, 4091, 4093, 6079, 4094,
     6102, 6104, 6120, 4095]
  , [     6103, 6105, 6121, 6106, 6108, 6124, 6132, 6107, 6109, 6125, 6110, 6126,
     6134, 6136, 6111, 6127, 6135, 6137, 7149, 6138, 6140, 7158, 7160, 6139,
     6141, 7159, 6142, 7656, 7162, 7164, 6143, 7657, 7163, 7165, 7660, 7166,
     7643, 7645, 7661, 7167, 7662, 7670, 7672, 7647, 7663, 7671, 7673]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 687,
    maskSum lsU (getMask i) = i + 209 := by decide

theorem M_ok : ∀ i ∈ Finset.range 687,
    maskSum lsU (getMask i) = i + 209 := by
  intro i hi
  have hi' : i < 687 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 209 ≤ n → n ≤ 895 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 209), ?_⟩
  have h := M_ok (n - 209) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 209 ≤ n → n + 209 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 209 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 209 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (209 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4671415
