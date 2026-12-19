import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `642` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·231 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 231

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (15, 2), (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (15, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (15, 3), (8, 4), (16, 3),
   (3, 8), (3, 9), (12, 4), (8, 5), (15, 4),
   (3, 10), (16, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (15, 5), (16, 5), (3, 13), (8, 7),
   (12, 6), (3, 14), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 872 + 231 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     638, 510, 676, 639, 511, 677, 654, 665, 681, 655, 678, 689,
     663, 668, 684, 667, 669, 685, 781, 691, 693, 670, 686, 697,
     671, 687, 783, 715, 695, 700, 723, 699, 701, 718, 729, 745,
     719, 702, 753, 727, 703, 748, 731, 733, 749, 823, 755, 757,
     734, 750, 761, 735, 751, 847, 830, 759, 764, 831, 763, 765,
     861, 877, 2123, 883]
  , [     766, 862, 878, 767, 863, 879, 901, 2127, 887, 892, 928, 891,
     893, 929, 903, 908, 4157, 894, 909, 932, 895, 917, 933, 910,
     921, 937, 911, 934, 945, 919, 924, 940, 923, 925, 941, 1293,
     947, 949, 926, 942, 953, 927, 943, 1295, 971, 951, 956, 979,
     955, 957, 974, 985, 1001, 975, 958, 1009, 983, 959, 1004, 987,
     989, 1005, 1335, 1011]
  , [     1013, 990, 1006, 1017, 991, 1007, 1359, 1342, 1015, 1020, 1343, 1019,
     1021, 1373, 1389, 2285, 1395, 1022, 1374, 1390, 1023, 1375, 1391, 1413,
     2383, 1399, 1404, 1440, 1403, 1405, 1441, 1415, 1420, 1547, 1406, 1421,
     1444, 1407, 1429, 1445, 1422, 1433, 1449, 1423, 1446, 1457, 1431, 1436,
     1452, 1435, 1437, 1453, 1587, 1459, 1461, 1438, 1454, 1465, 1439, 1455,
     1611, 1483, 1463, 1468]
  , [     1491, 1467, 1469, 1486, 1497, 1513, 1487, 1470, 1521, 1495, 1471, 1516,
     1499, 1501, 1517, 1651, 1523, 1525, 1502, 1518, 1529, 1503, 1519, 2537,
     1655, 1527, 1532, 1659, 1531, 1533, 1671, 1676, 2541, 1662, 1534, 1700,
     1663, 1535, 1701, 1678, 1689, 1705, 1679, 1702, 1713, 1687, 1692, 1708,
     1691, 1693, 1709, 1805, 1715, 1717, 1694, 1710, 1721, 1695, 1711, 1807,
     1739, 1719, 1724, 1747]
  , [     1723, 1725, 1742, 1753, 1769, 1743, 1726, 1777, 1751, 1727, 1772, 1755,
     1757, 1773, 1847, 1779, 1781, 1758, 1774, 1785, 1759, 1775, 1871, 1854,
     1783, 1788, 1855, 1787, 1789, 1885, 1901, 2797, 1907, 1790, 1886, 1902,
     1791, 1887, 1903, 1925, 2895, 1911, 1916, 1952, 1915, 1917, 1953, 1927,
     1932, 4846, 1918, 1933, 1956, 1919, 1941, 1957, 1934, 1945, 1961, 1935,
     1958, 1969, 1943, 1948]
  , [     1964, 1947, 1949, 1965, 2942, 1971, 1973, 1950, 1966, 1977, 1951, 1967,
     2985, 1995, 1975, 1980, 2003, 1979, 1981, 1998, 2009, 2025, 1999, 1982,
     2033, 2007, 1983, 2028, 2011, 2013, 2029, 3019, 2035, 2037, 2014, 2030,
     2041, 2015, 2031, 3049, 3023, 2039, 2044, 3031, 2043, 2045, 3035, 3037,
     3053, 3383, 2046, 3061, 3038, 2047, 3065, 3039, 3055, 3407, 3390, 3063,
     3068, 3391, 3067, 3069]
  , [     3421, 3437, 5102, 3443, 3070, 3422, 3438, 3071, 3423, 3439, 3461, 5115,
     3447, 3452, 3488, 3451, 3453, 3489, 3463, 3468, 3595, 3454, 3469, 3492,
     3455, 3477, 3493, 3470, 3481, 3497, 3471, 3494, 3505, 3479, 3484, 3500,
     3483, 3485, 3501, 3635, 3507, 3509, 3486, 3502, 3513, 3487, 3503, 3659,
     3531, 3511, 3516, 3539, 3515, 3517, 3534, 3545, 3561, 3535, 3518, 3569,
     3543, 3519, 3564, 3547]
  , [     3549, 3565, 3699, 3571, 3573, 3550, 3566, 3577, 3551, 3567, 5567, 3703,
     3575, 3580, 3707, 3579, 3581, 3719, 3724, 5614, 3710, 3582, 3748, 3711,
     3583, 3749, 3726, 3737, 3753, 3727, 3750, 3761, 3735, 3740, 3756, 3739,
     3741, 3757, 3853, 3763, 3765, 3742, 3758, 3769, 3743, 3759, 3855, 3787,
     3767, 3772, 3795, 3771, 3773, 3790, 3801, 3817, 3791, 3774, 3825, 3799,
     3775, 3820, 3803, 3805]
  , [     3821, 3895, 3827, 3829, 3806, 3822, 3833, 3807, 3823, 3919, 3902, 3831,
     3836, 3903, 3835, 3837, 3933, 3949, 5870, 3955, 3838, 3934, 3950, 3839,
     3935, 3951, 3973, 5883, 3959, 3964, 4000, 3963, 3965, 4001, 3975, 3980,
     5887, 3966, 3981, 4004, 3967, 3989, 4005, 3982, 3993, 4009, 3983, 4006,
     4017, 3991, 3996, 4012, 3995, 3997, 4013, 6053, 4019, 4021, 3998, 4014,
     4025, 3999, 4015, 6044]
  , [     4043, 4023, 4028, 4051, 4027, 4029, 4046, 4057, 4073, 4047, 4030, 4081,
     4055, 4031, 4076, 4059, 4061, 4077, 6077, 4083, 4085, 4062, 4078, 4089,
     4063, 4079, 6079, 6124, 4087, 4092, 6125, 4091, 4093, 6133, 6110, 6126,
     6137, 4094, 6127, 7145, 4095, 6135, 6140, 7127, 6139, 6141, 7131, 7133,
     7149, 7479, 6142, 7157, 7134, 6143, 7161, 7135, 7151, 7503, 7486, 7159,
     7164, 7487, 7163, 7165]
  , [     7517, 7533]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 642,
    maskSum lsU (getMask i) = i + 231 := by decide

theorem M_ok : ∀ i ∈ Finset.range 642,
    maskSum lsU (getMask i) = i + 231 := by
  intro i hi
  have hi' : i < 642 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 231 ≤ n → n ≤ 872 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 231), ?_⟩
  have h := M_ok (n - 231) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 231 ≤ n → n + 231 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 231 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 231 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (231 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121516
