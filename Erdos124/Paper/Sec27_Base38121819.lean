import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `684` entries for the `13` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·315 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 315

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (19, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (8, 4), (18, 3), (3, 8),
   (19, 3), (3, 9), (12, 4), (8, 5), (3, 10),
   (18, 4), (19, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (3, 13), (18, 5), (8, 7), (19, 5),
   (12, 6), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 998 + 315 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     914, 916, 932, 894, 917, 933, 895, 921, 937, 918, 934, 944,
     919, 924, 940, 923, 925, 941, 966, 946, 948, 926, 942, 949,
     927, 943, 953, 978, 950, 996, 974, 951, 956, 975, 955, 957,
     982, 998, 1008, 983, 958, 1004, 987, 959, 1005, 1234, 1010, 1012,
     990, 1006, 1013, 991, 1007, 1017, 1238, 1014, 1264, 1239, 1015, 1020,
     1243, 1019, 1021, 1334]
  , [     1266, 1268, 1246, 1022, 1269, 1247, 1023, 1273, 1382, 1270, 1367, 1342,
     1271, 1276, 1343, 1275, 1277, 1394, 1396, 1374, 1390, 1278, 1375, 1391,
     1279, 1542, 1398, 1424, 1440, 1399, 1404, 1441, 1403, 1405, 1554, 1426,
     1428, 1444, 1406, 1429, 1445, 1407, 1433, 1449, 1430, 1446, 1456, 1431,
     1436, 1452, 1435, 1437, 1453, 1478, 1458, 1460, 1438, 1454, 1461, 1439,
     1455, 1465, 1490, 1462]
  , [     1508, 1486, 1463, 1468, 1487, 1467, 1469, 1494, 1510, 1520, 1495, 1470,
     1516, 1499, 1471, 1517, 1650, 1522, 1524, 1502, 1518, 1525, 1503, 1519,
     1529, 1654, 1526, 1696, 1655, 1527, 1532, 1659, 1531, 1533, 1682, 1684,
     1700, 1662, 1534, 1701, 1663, 1535, 1705, 1686, 1702, 1712, 1687, 1692,
     1708, 1691, 1693, 1709, 1734, 1714, 1716, 1694, 1710, 1717, 1695, 1711,
     1721, 1746, 1718, 1764]
  , [     1742, 1719, 1724, 1743, 1723, 1725, 1750, 1766, 1776, 1751, 1726, 1772,
     1755, 1727, 1773, 1846, 1778, 1780, 1758, 1774, 1781, 1759, 1775, 1785,
     1894, 1782, 1879, 1854, 1783, 1788, 1855, 1787, 1789, 1906, 1908, 1886,
     1902, 1790, 1887, 1903, 1791, 2553, 1910, 1936, 1952, 1911, 1916, 1953,
     1915, 1917, 2557, 1938, 1940, 1956, 1918, 1941, 1957, 1919, 1945, 1961,
     1942, 1958, 1968, 1943]
  , [     1948, 1964, 1947, 1949, 1965, 1990, 1970, 1972, 1950, 1966, 1973, 1951,
     1967, 1977, 2002, 1974, 2020, 1998, 1975, 1980, 1999, 1979, 1981, 2006,
     2022, 2032, 2007, 1982, 2028, 2011, 1983, 2029, 2870, 2034, 2036, 2014,
     2030, 2037, 2015, 2031, 2041, 2918, 2038, 2903, 2878, 2039, 2044, 2879,
     2043, 2045, 2930, 2932, 2910, 2926, 2046, 2911, 2927, 2047, 3158, 2934,
     2960, 2976, 2935, 2940]
  , [     2977, 2939, 2941, 4799, 2962, 2964, 2980, 2942, 2965, 2981, 2943, 2969,
     2985, 2966, 2982, 2992, 2967, 2972, 2988, 2971, 2973, 2989, 3014, 2994,
     2996, 2974, 2990, 2997, 2975, 2991, 3001, 3026, 2998, 3044, 3022, 2999,
     3004, 3023, 3003, 3005, 3030, 3046, 3056, 3031, 3006, 3052, 3035, 3007,
     3053, 3282, 3058, 3060, 3038, 3054, 3061, 3039, 3055, 3065, 3286, 3062,
     3312, 3287, 3063, 3068]
  , [     3291, 3067, 3069, 3382, 3314, 3316, 3294, 3070, 3317, 3295, 3071, 3321,
     3430, 3318, 3415, 3390, 3319, 3324, 3391, 3323, 3325, 3442, 3444, 3422,
     3438, 3326, 3423, 3439, 3327, 3590, 3446, 3472, 3488, 3447, 3452, 3489,
     3451, 3453, 3602, 3474, 3476, 3492, 3454, 3477, 3493, 3455, 3481, 3497,
     3478, 3494, 3504, 3479, 3484, 3500, 3483, 3485, 3501, 3526, 3506, 3508,
     3486, 3502, 3509, 3487]
  , [     3503, 3513, 3538, 3510, 3556, 3534, 3511, 3516, 3535, 3515, 3517, 3542,
     3558, 3568, 3543, 3518, 3564, 3547, 3519, 3565, 3698, 3570, 3572, 3550,
     3566, 3573, 3551, 3567, 3577, 3702, 3574, 3744, 3703, 3575, 3580, 3707,
     3579, 3581, 3730, 3732, 3748, 3710, 3582, 3749, 3711, 3583, 3753, 3734,
     3750, 3760, 3735, 3740, 3756, 3739, 3741, 3757, 3782, 3762, 3764, 3742,
     3758, 3765, 3743, 3759]
  , [     3769, 3794, 3766, 3812, 3790, 3767, 3772, 3791, 3771, 3773, 3798, 3814,
     3824, 3799, 3774, 3820, 3803, 3775, 3821, 3894, 3826, 3828, 3806, 3822,
     3829, 3807, 3823, 3833, 3942, 3830, 3927, 3902, 3831, 3836, 3903, 3835,
     3837, 3954, 3956, 3934, 3950, 3838, 3935, 3951, 3839, 5819, 3958, 3984,
     4000, 3959, 3964, 4001, 3963, 3965, 5823, 3986, 3988, 4004, 3966, 3989,
     4005, 3967, 3993, 4009]
  , [     3990, 4006, 4016, 3991, 3996, 4012, 3995, 3997, 4013, 4038, 4018, 4020,
     3998, 4014, 4021, 3999, 4015, 4025, 4050, 4022, 4068, 4046, 4023, 4028,
     4047, 4027, 4029, 4054, 4070, 4080, 4055, 4030, 4076, 4059, 4031, 4077,
     6057, 4082, 4084, 4062, 4078, 4085, 4063, 4079, 4089, 6061, 4086, 6066,
     6068, 4087, 4092, 6069, 4091, 4093, 6073, 6098, 6070, 6116, 4094, 6071,
     6076, 4095, 6075, 6077]
  , [     6102, 6118, 6128, 6103, 6078, 6124, 6107, 6079, 6125, 6966, 6130, 6132,
     6110, 6126, 6133, 6111, 6127, 6137, 7014, 6134, 6999, 6974, 6135, 6140,
     6975, 6139, 6141, 7026, 7028, 7006, 7022, 6142, 7007, 7023, 6143, 7254,
     7030, 7056, 7072, 7031, 7036, 7073, 7035, 7037]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 684,
    maskSum lsU (getMask i) = i + 315 := by decide

theorem M_ok : ∀ i ∈ Finset.range 684,
    maskSum lsU (getMask i) = i + 315 := by
  intro i hi
  have hi' : i < 684 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 315 ≤ n → n ≤ 998 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 315), ?_⟩
  have h := M_ok (n - 315) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 315 ≤ n → n + 315 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 315 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 315 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (315 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121819
