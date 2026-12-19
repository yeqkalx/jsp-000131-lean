import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 9, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 9, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `682` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·193 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4591416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 9, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 193

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (9, 2), (5, 3),
   (14, 2), (4, 4), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (9, 2), (5, 3),
   (14, 2), (4, 4), (16, 2), (5, 4), (9, 3),
   (4, 5), (14, 3), (5, 5), (4, 6), (16, 3),
   (9, 4), (5, 6), (4, 7), (14, 4), (9, 5),
   (4, 8), (16, 4), (5, 7), (4, 9), (5, 8),
   (9, 6), (14, 5), (4, 10), (16, 5), (5, 9),
   (4, 11), (9, 7), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 874 + 193 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     415, 606, 439, 442, 461, 462, 469, 443, 634, 463, 646, 445,
     446, 497, 498, 650, 447, 638, 499, 651, 477, 478, 501, 502,
     654, 479, 662, 503, 506, 784, 663, 666, 507, 690, 709, 667,
     509, 510, 787, 669, 670, 511, 694, 790, 671, 783, 695, 698,
     717, 718, 725, 699, 795, 719, 819, 701, 702, 753, 754, 822,
     703, 799, 755, 823]
  , [     733, 734, 757, 758, 827, 735, 847, 759, 762, 830, 881, 882,
     763, 831, 1143, 883, 765, 766, 862, 885, 886, 767, 863, 1149,
     887, 890, 901, 902, 1151, 891, 1165, 903, 906, 893, 894, 1167,
     907, 1175, 895, 1201, 909, 910, 917, 918, 1203, 911, 1181, 919,
     922, 945, 946, 965, 923, 1207, 947, 1229, 925, 926, 949, 950,
     1231, 927, 1213, 951]
  , [     954, 973, 974, 981, 955, 1267, 975, 1245, 957, 958, 1009, 1010,
     1247, 959, 1271, 1011, 1342, 989, 990, 1013, 1014, 1554, 991, 1277,
     1015, 1018, 1397, 1398, 1279, 1019, 1558, 1399, 1402, 1021, 1022, 1562,
     1403, 1586, 1023, 1418, 1405, 1406, 2205, 1419, 1566, 1407, 1590, 1421,
     1422, 1429, 1430, 1594, 1423, 1614, 1431, 1434, 1457, 1458, 1477, 1435,
     1598, 1459, 1650, 1437]
  , [     1438, 1461, 1462, 2269, 1439, 1630, 1463, 1466, 1485, 1486, 1493, 1467,
     1658, 1487, 1670, 1469, 1470, 1521, 1522, 1674, 1471, 1662, 1523, 1675,
     1501, 1502, 1525, 1526, 1678, 1503, 1686, 1527, 1530, 1808, 1687, 1690,
     1531, 1714, 1733, 1691, 1533, 1534, 1811, 1693, 1694, 1535, 1718, 1814,
     1695, 1807, 1719, 1722, 1741, 1742, 1749, 1723, 1819, 1743, 1843, 1725,
     1726, 1777, 1778, 1846]
  , [     1727, 1823, 1779, 1847, 1757, 1758, 1781, 1782, 1851, 1759, 1871, 1783,
     1786, 1854, 1905, 1906, 1787, 1855, 2547, 1907, 1789, 1790, 1886, 1909,
     1910, 1791, 1887, 2551, 1911, 1914, 1925, 1926, 2555, 1915, 2757, 1927,
     1930, 1917, 1918, 2717, 1931, 2559, 1919, 2838, 1933, 1934, 1941, 1942,
     2765, 1935, 2773, 1943, 1946, 1969, 1970, 1989, 1947, 2801, 1971, 2870,
     1949, 1950, 1973, 1974]
  , [     2781, 1951, 2805, 1975, 1978, 1997, 1998, 2005, 1979, 2878, 1999, 2930,
     1981, 1982, 2033, 2034, 2813, 1983, 2910, 2035, 2934, 2013, 2014, 2037,
     2038, 2938, 2015, 2950, 2039, 2042, 3213, 2951, 2954, 2043, 2942, 3215,
     2955, 2045, 2046, 3249, 2957, 2958, 2047, 2966, 3251, 2959, 3229, 2967,
     2970, 2993, 2994, 3013, 2971, 3255, 2995, 3277, 2973, 2974, 2997, 2998,
     3279, 2975, 3261, 2999]
  , [     3002, 3021, 3022, 3029, 3003, 3315, 3023, 3293, 3005, 3006, 3057, 3058,
     3295, 3007, 3319, 3059, 3390, 3037, 3038, 3061, 3062, 3602, 3039, 3325,
     3063, 3066, 3445, 3446, 3327, 3067, 3606, 3447, 3450, 3069, 3070, 3610,
     3451, 3634, 3071, 3466, 3453, 3454, 6301, 3467, 3614, 3455, 3638, 3469,
     3470, 3477, 3478, 3642, 3471, 3662, 3479, 3482, 3505, 3506, 3525, 3483,
     3646, 3507, 3698, 3485]
  , [     3486, 3509, 3510, 6365, 3487, 3678, 3511, 3514, 3533, 3534, 3541, 3515,
     3706, 3535, 3718, 3517, 3518, 3569, 3570, 3722, 3519, 3710, 3571, 3723,
     3549, 3550, 3573, 3574, 3726, 3551, 3734, 3575, 3578, 3856, 3735, 3738,
     3579, 3762, 3781, 3739, 3581, 3582, 3859, 3741, 3742, 3583, 3766, 3862,
     3743, 3855, 3767, 3770, 3789, 3790, 3797, 3771, 3867, 3791, 3891, 3773,
     3774, 3825, 3826, 3894]
  , [     3775, 3871, 3827, 3895, 3805, 3806, 3829, 3830, 3899, 3807, 3919, 3831,
     3834, 3902, 3953, 3954, 3835, 3903, 6643, 3955, 3837, 3838, 3934, 3957,
     3958, 3839, 3935, 6647, 3959, 3962, 3973, 3974, 6651, 3963, 6853, 3975,
     3978, 3965, 3966, 6813, 3979, 6655, 3967, 6934, 3981, 3982, 3989, 3990,
     6861, 3983, 6869, 3991, 3994, 4017, 4018, 4037, 3995, 6897, 4019, 6966,
     3997, 3998, 4021, 4022]
  , [     6877, 3999, 6901, 4023, 4026, 4045, 4046, 4053, 4027, 6974, 4047, 7026,
     4029, 4030, 4081, 4082, 6909, 4031, 7006, 4083, 7030, 4061, 4062, 4085,
     4086, 7034, 4063, 7046, 4087, 4090, 7309, 7047, 7050, 4091, 7038, 7311,
     7051, 4093, 4094, 7345, 7053, 7054, 4095, 7062, 7347, 7055, 7325, 7063,
     7066, 7089, 7090, 7109, 7067, 7351, 7091, 7373, 7069, 7070, 7093, 7094,
     7375, 7071, 7357, 7095]
  , [     7098, 7117, 7118, 7125, 7099, 7411, 7119, 7389, 7101, 7102, 7153, 7154,
     7391, 7103, 7415, 7155, 7486, 7133, 7134, 7157, 7158, 7698, 7135, 7421,
     7159, 7162, 7541, 7542, 7423, 7163, 7702, 7543, 7546, 7165, 7166, 7706,
     7547, 7730, 7167, 7562, 7549, 7550]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 682,
    maskSum lsU (getMask i) = i + 193 := by decide

theorem M_ok : ∀ i ∈ Finset.range 682,
    maskSum lsU (getMask i) = i + 193 := by
  intro i hi
  have hi' : i < 682 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 193 ≤ n → n ≤ 874 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 193), ?_⟩
  have h := M_ok (n - 193) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 193 ≤ n → n + 193 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 193 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 193 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (193 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4591416
