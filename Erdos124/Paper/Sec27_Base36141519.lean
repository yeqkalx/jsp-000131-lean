import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 14, 15, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 14, 15, 19}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `665` entries for the `13` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·213 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36141519

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 14, 15, 19}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 213

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (15, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (14, 1), (15, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (14, 2),
   (6, 3), (15, 2), (3, 5), (19, 2), (3, 6),
   (6, 4), (3, 7), (14, 3), (15, 3), (3, 8),
   (19, 3), (6, 5), (3, 9), (14, 4), (6, 6),
   (15, 4), (3, 10), (19, 4), (3, 11), (6, 7),
   (3, 12), (14, 5), (15, 5), (3, 13), (6, 8),
   (19, 5), (3, 14), (14, 6), (6, 9), (15, 6),
   (3, 15), (3, 16), (19, 6), (6, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 877 + 213 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     521, 519, 544, 522, 530, 545, 523, 531, 546, 525, 533, 547,
     526, 534, 549, 527, 535, 550, 538, 553, 551, 539, 554, 562,
     541, 555, 563, 542, 557, 565, 543, 558, 566, 587, 559, 567,
     589, 570, 611, 590, 571, 613, 591, 573, 614, 602, 574, 615,
     603, 575, 626, 605, 619, 627, 606, 621, 629, 607, 622, 630,
     669, 623, 631, 670]
  , [     634, 693, 671, 635, 694, 715, 637, 695, 717, 638, 739, 718,
     639, 741, 719, 701, 742, 730, 702, 743, 731, 703, 754, 733,
     747, 755, 734, 749, 757, 735, 750, 758, 783, 751, 759, 794,
     762, 807, 795, 763, 818, 797, 765, 819, 798, 766, 821, 799,
     767, 822, 843, 815, 823, 845, 826, 867, 846, 827, 869, 847,
     829, 870, 858, 830]
  , [     871, 859, 831, 882, 861, 875, 883, 862, 877, 885, 863, 878,
     886, 925, 879, 887, 926, 890, 949, 927, 891, 950, 971, 893,
     951, 973, 894, 995, 974, 895, 997, 975, 957, 998, 986, 958,
     999, 987, 959, 1010, 989, 1003, 1011, 990, 1005, 1013, 991, 1006,
     1014, 1407, 1007, 1015, 1469, 1018, 1498, 1470, 1019, 1499, 1471, 1021,
     1501, 1515, 1022, 1502]
  , [     1517, 1023, 1503, 1518, 1526, 2525, 1519, 1527, 2526, 1530, 1537, 2527,
     1531, 1538, 4559, 1533, 1539, 4570, 1534, 1541, 4571, 1535, 1542, 4573,
     1545, 1543, 1568, 1546, 1554, 1569, 1547, 1555, 1570, 1549, 1557, 1571,
     1550, 1558, 1573, 1551, 1559, 1574, 1562, 1577, 1575, 1563, 1578, 1586,
     1565, 1579, 1587, 1566, 1581, 1589, 1567, 1582, 1590, 1611, 1583, 1591,
     1613, 1594, 1635, 1614]
  , [     1595, 1637, 1615, 1597, 1638, 1626, 1598, 1639, 1627, 1599, 1650, 1629,
     1643, 1651, 1630, 1645, 1653, 1631, 1646, 1654, 1693, 1647, 1655, 1694,
     1658, 1717, 1695, 1659, 1718, 1739, 1661, 1719, 1741, 1662, 1763, 1742,
     1663, 1765, 1743, 1725, 1766, 1754, 1726, 1767, 1755, 1727, 1778, 1757,
     1771, 1779, 1758, 1773, 1781, 1759, 1774, 1782, 1807, 1775, 1783, 1818,
     1786, 1831, 1819, 1787]
  , [     1842, 1821, 1789, 1843, 1822, 1790, 1845, 1823, 1791, 1846, 1867, 1839,
     1847, 1869, 1850, 1891, 1870, 1851, 1893, 1871, 1853, 1894, 1882, 1854,
     1895, 1883, 1855, 1906, 1885, 1899, 1907, 1886, 1901, 1909, 1887, 1902,
     1910, 1949, 1903, 1911, 1950, 1914, 1973, 1951, 1915, 1974, 1995, 1917,
     1975, 1997, 1918, 2019, 1998, 1919, 2021, 1999, 1981, 2022, 2010, 1982,
     2023, 2011, 1983, 2034]
  , [     2013, 2027, 2035, 2014, 2029, 2037, 2015, 2030, 2038, 3037, 2031, 2039,
     3038, 2042, 3061, 3039, 2043, 3062, 3455, 2045, 3063, 3517, 2046, 3546,
     3518, 2047, 3547, 3519, 3069, 3549, 3563, 3070, 3550, 3565, 3071, 3551,
     3566, 3574, 5111, 3567, 3575, 5594, 3578, 3585, 5595, 3579, 3586, 5597,
     3581, 3587, 5598, 3582, 3589, 5599, 3583, 3590, 6621, 3593, 3591, 3616,
     3594, 3602, 3617, 3595]
  , [     3603, 3618, 3597, 3605, 3619, 3598, 3606, 3621, 3599, 3607, 3622, 3610,
     3625, 3623, 3611, 3626, 3634, 3613, 3627, 3635, 3614, 3629, 3637, 3615,
     3630, 3638, 3659, 3631, 3639, 3661, 3642, 3683, 3662, 3643, 3685, 3663,
     3645, 3686, 3674, 3646, 3687, 3675, 3647, 3698, 3677, 3691, 3699, 3678,
     3693, 3701, 3679, 3694, 3702, 3741, 3695, 3703, 3742, 3706, 3765, 3743,
     3707, 3766, 3787, 3709]
  , [     3767, 3789, 3710, 3811, 3790, 3711, 3813, 3791, 3773, 3814, 3802, 3774,
     3815, 3803, 3775, 3826, 3805, 3819, 3827, 3806, 3821, 3829, 3807, 3822,
     3830, 3855, 3823, 3831, 3866, 3834, 3879, 3867, 3835, 3890, 3869, 3837,
     3891, 3870, 3838, 3893, 3871, 3839, 3894, 3915, 3887, 3895, 3917, 3898,
     3939, 3918, 3899, 3941, 3919, 3901, 3942, 3930, 3902, 3943, 3931, 3903,
     3954, 3933, 3947, 3955]
  , [     3934, 3949, 3957, 3935, 3950, 3958, 3997, 3951, 3959, 3998, 3962, 4021,
     3999, 3963, 4022, 4043, 3965, 4023, 4045, 3966, 4067, 4046, 3967, 4069,
     4047, 4029, 4070, 4058, 4030, 4071, 4059, 4031, 4082, 4061, 4075, 4083,
     4062, 4077, 4085, 4063, 4078, 4086, 6095, 4079, 4087, 6106, 4090, 6119,
     6107, 4091, 6130, 6109, 4093, 6131, 6110, 4094, 6133, 6111, 4095, 6134,
     7133, 6127, 6135, 7134]
  , [     6138, 7157, 7135, 6139, 7158, 7551, 6141, 7159, 7613, 6142, 7642, 7614,
     6143, 7643, 7615, 7165, 7645, 7659, 7166, 7646, 7661, 7167, 7647, 7662,
     7670]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 665,
    maskSum lsU (getMask i) = i + 213 := by decide

theorem M_ok : ∀ i ∈ Finset.range 665,
    maskSum lsU (getMask i) = i + 213 := by
  intro i hi
  have hi' : i < 665 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 213 ≤ n → n ≤ 877 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 213), ?_⟩
  have h := M_ok (n - 213) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 213 ≤ n → n + 213 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 213 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 213 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (213 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36141519
