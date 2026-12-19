import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 14, 15, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 14, 15, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `659` entries for the `13` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·219 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36141525

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 14, 15, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 219

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (15, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (15, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (15, 2), (3, 5), (25, 2), (3, 6),
   (6, 4), (3, 7), (14, 3), (15, 3), (3, 8),
   (6, 5), (25, 3), (3, 9), (14, 4), (6, 6),
   (15, 4), (3, 10), (3, 11), (6, 7), (25, 4),
   (3, 12), (14, 5), (15, 5), (3, 13), (6, 8),
   (3, 14), (14, 6), (25, 5), (6, 9), (15, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 877 + 219 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     523, 531, 544, 525, 533, 545, 526, 534, 546, 527, 535, 547,
     538, 579, 549, 539, 552, 550, 541, 553, 551, 542, 554, 562,
     543, 555, 563, 587, 557, 565, 589, 558, 566, 590, 559, 567,
     591, 570, 611, 602, 571, 613, 603, 573, 614, 605, 574, 615,
     606, 575, 626, 607, 619, 627, 669, 621, 629, 670, 622, 630,
     671, 623, 631, 715]
  , [     634, 693, 717, 635, 694, 718, 637, 695, 719, 638, 739, 730,
     639, 741, 731, 701, 742, 733, 702, 743, 734, 703, 754, 735,
     747, 755, 783, 749, 757, 794, 750, 758, 795, 751, 759, 797,
     762, 807, 798, 763, 818, 799, 765, 819, 843, 766, 821, 845,
     767, 822, 846, 815, 823, 847, 826, 867, 858, 827, 869, 859,
     829, 870, 861, 830]
  , [     871, 862, 831, 882, 863, 875, 883, 925, 877, 885, 926, 878,
     886, 927, 879, 887, 971, 890, 949, 973, 891, 950, 974, 893,
     951, 975, 894, 995, 986, 895, 997, 987, 957, 998, 989, 958,
     999, 990, 959, 1010, 991, 1003, 1011, 1405, 1005, 1013, 1406, 1006,
     1014, 1407, 1007, 1015, 1469, 1018, 1501, 1470, 1019, 1502, 1471, 1021,
     1503, 1515, 1022, 2525]
  , [     1517, 1023, 2526, 1518, 1526, 2527, 1519, 1527, 4559, 1530, 1539, 4570,
     1531, 1541, 4571, 1533, 1542, 4573, 1534, 1543, 4574, 1535, 1554, 4575,
     1547, 1555, 1568, 1549, 1557, 1569, 1550, 1558, 1570, 1551, 1559, 1571,
     1562, 1603, 1573, 1563, 1576, 1574, 1565, 1577, 1575, 1566, 1578, 1586,
     1567, 1579, 1587, 1611, 1581, 1589, 1613, 1582, 1590, 1614, 1583, 1591,
     1615, 1594, 1635, 1626]
  , [     1595, 1637, 1627, 1597, 1638, 1629, 1598, 1639, 1630, 1599, 1650, 1631,
     1643, 1651, 1693, 1645, 1653, 1694, 1646, 1654, 1695, 1647, 1655, 1739,
     1658, 1717, 1741, 1659, 1718, 1742, 1661, 1719, 1743, 1662, 1763, 1754,
     1663, 1765, 1755, 1725, 1766, 1757, 1726, 1767, 1758, 1727, 1778, 1759,
     1771, 1779, 1807, 1773, 1781, 1818, 1774, 1782, 1819, 1775, 1783, 1821,
     1786, 1831, 1822, 1787]
  , [     1842, 1823, 1789, 1843, 1867, 1790, 1845, 1869, 1791, 1846, 1870, 1839,
     1847, 1871, 1850, 1891, 1882, 1851, 1893, 1883, 1853, 1894, 1885, 1854,
     1895, 1886, 1855, 1906, 1887, 1899, 1907, 1949, 1901, 1909, 1950, 1902,
     1910, 1951, 1903, 1911, 1995, 1914, 1973, 1997, 1915, 1974, 1998, 1917,
     1975, 1999, 1918, 2019, 2010, 1919, 2021, 2011, 1981, 2022, 2013, 1982,
     2023, 2014, 1983, 2034]
  , [     2015, 2027, 2035, 3037, 2029, 2037, 3038, 2030, 2038, 3039, 2031, 2039,
     3453, 2042, 3061, 3454, 2043, 3062, 3455, 2045, 3063, 3517, 2046, 3549,
     3518, 2047, 3550, 3519, 3069, 3551, 3563, 3070, 5109, 3565, 3071, 5110,
     3566, 3574, 5111, 3567, 3575, 5597, 3578, 3587, 5598, 3579, 3589, 5599,
     3581, 3590, 6621, 3582, 3591, 6622, 3583, 3602, 6623, 3595, 3603, 3616,
     3597, 3605, 3617, 3598]
  , [     3606, 3618, 3599, 3607, 3619, 3610, 3651, 3621, 3611, 3624, 3622, 3613,
     3625, 3623, 3614, 3626, 3634, 3615, 3627, 3635, 3659, 3629, 3637, 3661,
     3630, 3638, 3662, 3631, 3639, 3663, 3642, 3683, 3674, 3643, 3685, 3675,
     3645, 3686, 3677, 3646, 3687, 3678, 3647, 3698, 3679, 3691, 3699, 3741,
     3693, 3701, 3742, 3694, 3702, 3743, 3695, 3703, 3787, 3706, 3765, 3789,
     3707, 3766, 3790, 3709]
  , [     3767, 3791, 3710, 3811, 3802, 3711, 3813, 3803, 3773, 3814, 3805, 3774,
     3815, 3806, 3775, 3826, 3807, 3819, 3827, 3855, 3821, 3829, 3866, 3822,
     3830, 3867, 3823, 3831, 3869, 3834, 3879, 3870, 3835, 3890, 3871, 3837,
     3891, 3915, 3838, 3893, 3917, 3839, 3894, 3918, 3887, 3895, 3919, 3898,
     3939, 3930, 3899, 3941, 3931, 3901, 3942, 3933, 3902, 3943, 3934, 3903,
     3954, 3935, 3947, 3955]
  , [     3997, 3949, 3957, 3998, 3950, 3958, 3999, 3951, 3959, 4043, 3962, 4021,
     4045, 3963, 4022, 4046, 3965, 4023, 4047, 3966, 4067, 4058, 3967, 4069,
     4059, 4029, 4070, 4061, 4030, 4071, 4062, 4031, 4082, 4063, 4075, 4083,
     6095, 4077, 4085, 6106, 4078, 4086, 6107, 4079, 4087, 6109, 4090, 6119,
     6110, 4091, 6130, 6111, 4093, 6131, 7133, 4094, 6133, 7134, 4095, 6134,
     7135, 6127, 6135, 7549]
  , [     6138, 7157, 7550, 6139, 7158, 7551, 6141, 7159, 7613, 6142, 7645, 7614,
     6143, 7646, 7615, 7165, 7647, 7659, 7166]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 659,
    maskSum lsU (getMask i) = i + 219 := by decide

theorem M_ok : ∀ i ∈ Finset.range 659,
    maskSum lsU (getMask i) = i + 219 := by
  intro i hi
  have hi' : i < 659 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 219 ≤ n → n ≤ 877 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 219), ?_⟩
  have h := M_ok (n - 219) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 219 ≤ n → n + 219 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 219 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 219 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (219 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36141525
