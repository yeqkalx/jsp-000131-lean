import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `666` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·307 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 307

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (18, 1),
   (19, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (7, 3), (19, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (18, 3), (3, 8),
   (19, 3), (7, 5), (3, 9), (12, 4), (3, 10),
   (18, 4), (7, 6), (19, 4), (3, 11), (12, 5),
   (3, 12), (7, 7), (3, 13), (18, 5), (19, 5),
   (12, 6), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 972 + 307 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     921, 887, 934, 892, 891, 935, 893, 923, 939, 925, 894, 946,
     976, 895, 942, 972, 927, 943, 973, 953, 950, 980, 974, 951,
     981, 956, 955, 985, 957, 998, 1232, 983, 958, 988, 987, 959,
     989, 1005, 1010, 1236, 990, 1006, 1237, 991, 1007, 1241, 1017, 1014,
     1295, 1239, 1015, 1244, 1020, 1019, 1245, 1021, 1266, 1307, 1246, 1022,
     1325, 1247, 1023, 1310]
  , [     1273, 1270, 1311, 1327, 1271, 1337, 1276, 1275, 1358, 1277, 1365, 1340,
     1339, 1278, 1341, 1382, 1279, 1367, 1342, 1372, 1371, 1343, 1373, 1389,
     1394, 1540, 1374, 1390, 1442, 1375, 1391, 1443, 1401, 1398, 1552, 1433,
     1399, 1446, 1404, 1403, 1447, 1405, 1435, 1451, 1437, 1406, 1458, 1488,
     1407, 1454, 1484, 1439, 1455, 1485, 1465, 1462, 1492, 1486, 1463, 1493,
     1468, 1467, 1497, 1469]
  , [     1510, 1567, 1495, 1470, 1500, 1499, 1471, 1501, 1517, 1522, 1596, 1502,
     1518, 1597, 1503, 1519, 1623, 1529, 1526, 1627, 1599, 1527, 1645, 1532,
     1531, 1630, 1533, 1698, 1631, 1647, 1534, 1657, 1654, 1535, 1689, 1655,
     1702, 1660, 1659, 1703, 1661, 1691, 1707, 1693, 1662, 1714, 1744, 1663,
     1710, 1740, 1695, 1711, 1741, 1721, 1718, 1748, 1742, 1719, 1749, 1724,
     1723, 1753, 1725, 1766]
  , [     1807, 1751, 1726, 1756, 1755, 1727, 1757, 1773, 1778, 1819, 1758, 1774,
     1837, 1759, 1775, 1822, 1785, 1782, 1823, 1839, 1783, 1849, 1788, 1787,
     1870, 1789, 1877, 1852, 1851, 1790, 1853, 1894, 1791, 1879, 1854, 1884,
     1883, 1855, 1885, 1901, 1906, 2555, 1886, 1902, 1954, 1887, 1903, 1955,
     1913, 1910, 2559, 1945, 1911, 1958, 1916, 1915, 1959, 1917, 1947, 1963,
     1949, 1918, 1970, 2000]
  , [     1919, 1966, 1996, 1951, 1967, 1997, 1977, 1974, 2004, 1998, 1975, 2005,
     1980, 1979, 2009, 1981, 2022, 2831, 2007, 1982, 2012, 2011, 1983, 2013,
     2029, 2034, 2843, 2014, 2030, 2861, 2015, 2031, 2846, 2041, 2038, 2847,
     2863, 2039, 2873, 2044, 2043, 2894, 2045, 2901, 2876, 2875, 2046, 2877,
     2918, 2047, 2903, 2878, 2908, 2907, 2879, 2909, 2925, 2930, 3156, 2910,
     2926, 2978, 2911, 2927]
  , [     2979, 2937, 2934, 4966, 2969, 2935, 2982, 2940, 2939, 2983, 2941, 2971,
     2987, 2973, 2942, 2994, 3024, 2943, 2990, 3020, 2975, 2991, 3021, 3001,
     2998, 3028, 3022, 2999, 3029, 3004, 3003, 3033, 3005, 3046, 3280, 3031,
     3006, 3036, 3035, 3007, 3037, 3053, 3058, 3284, 3038, 3054, 3285, 3039,
     3055, 3289, 3065, 3062, 3343, 3287, 3063, 3292, 3068, 3067, 3293, 3069,
     3314, 3355, 3294, 3070]
  , [     3373, 3295, 3071, 3358, 3321, 3318, 3359, 3375, 3319, 3385, 3324, 3323,
     3406, 3325, 3413, 3388, 3387, 3326, 3389, 3430, 3327, 3415, 3390, 3420,
     3419, 3391, 3421, 3437, 3442, 3588, 3422, 3438, 3490, 3423, 3439, 3491,
     3449, 3446, 3600, 3481, 3447, 3494, 3452, 3451, 3495, 3453, 3483, 3499,
     3485, 3454, 3506, 3536, 3455, 3502, 3532, 3487, 3503, 3533, 3513, 3510,
     3540, 3534, 3511, 3541]
  , [     3516, 3515, 3545, 3517, 3558, 3615, 3543, 3518, 3548, 3547, 3519, 3549,
     3565, 3570, 3644, 3550, 3566, 3645, 3551, 3567, 3671, 3577, 3574, 3675,
     3647, 3575, 3693, 3580, 3579, 3678, 3581, 3746, 3679, 3695, 3582, 3705,
     3702, 3583, 3737, 3703, 3750, 3708, 3707, 3751, 3709, 3739, 3755, 3741,
     3710, 3762, 3792, 3711, 3758, 3788, 3743, 3759, 3789, 3769, 3766, 3796,
     3790, 3767, 3797, 3772]
  , [     3771, 3801, 3773, 3814, 3855, 3799, 3774, 3804, 3803, 3775, 3805, 3821,
     3826, 3867, 3806, 3822, 3885, 3807, 3823, 3870, 3833, 3830, 3871, 3887,
     3831, 3897, 3836, 3835, 3918, 3837, 3925, 3900, 3899, 3838, 3901, 3942,
     3839, 3927, 3902, 3932, 3931, 3903, 3933, 3949, 3954, 5884, 3934, 3950,
     4002, 3935, 3951, 4003, 3961, 3958, 5990, 3993, 3959, 4006, 3964, 3963,
     4007, 3965, 3995, 4011]
  , [     3997, 3966, 4018, 4048, 3967, 4014, 4044, 3999, 4015, 4045, 4025, 4022,
     4052, 4046, 4023, 4053, 4028, 4027, 4057, 4029, 4070, 6066, 4055, 4030,
     4060, 4059, 4031, 4061, 4077, 4082, 6070, 4062, 4078, 6071, 4063, 4079,
     6075, 4089, 4086, 6118, 6927, 4087, 6078, 4092, 4091, 6079, 4093, 6125,
     6130, 6939, 4094, 6126, 6957, 4095, 6127, 6942, 6137, 6134, 6943, 6959,
     6135, 6969, 6140, 6139]
  , [     6990, 6141, 6997, 6972, 6971, 6142, 6973, 7014, 6143, 6999, 6974, 7004,
     7003, 6975, 7005, 7021, 7026, 7252, 7006, 7022, 7074, 7007, 7023, 7075,
     7033, 7030]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 666,
    maskSum lsU (getMask i) = i + 307 := by decide

theorem M_ok : ∀ i ∈ Finset.range 666,
    maskSum lsU (getMask i) = i + 307 := by
  intro i hi
  have hi' : i < 666 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 307 ≤ n → n ≤ 972 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 307), ?_⟩
  have h := M_ok (n - 307) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 307 ≤ n → n + 307 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 307 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 307 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (307 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121819
