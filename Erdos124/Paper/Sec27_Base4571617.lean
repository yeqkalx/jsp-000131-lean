import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `590` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·270 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 270

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (16, 1),
   (17, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (16, 2), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (16, 1),
   (17, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (16, 2), (17, 2), (7, 3), (5, 4),
   (4, 5), (7, 4), (5, 5), (4, 6), (16, 3),
   (17, 3), (5, 6), (4, 7), (7, 5), (4, 8),
   (16, 4), (5, 7), (17, 4), (7, 6), (4, 9),
   (5, 8), (7, 7), (4, 10), (16, 5), (17, 5),
   (5, 9), (4, 11), (7, 8), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 859 + 270 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     892, 935, 891, 1056, 893, 894, 938, 924, 940, 895, 939, 925,
     926, 942, 970, 994, 927, 943, 971, 995, 973, 953, 954, 1050,
     956, 975, 955, 1051, 957, 958, 986, 1002, 988, 959, 987, 1003,
     989, 990, 1006, 1081, 1082, 991, 1007, 1103, 1083, 4131, 1017, 1018,
     1114, 1020, 1116, 1019, 1115, 1021, 1022, 1118, 1134, 1186, 1023, 1119,
     1135, 1187, 1165, 1166]
  , [     1145, 1146, 1287, 1148, 1191, 1147, 1289, 1149, 1150, 1194, 1180, 1196,
     1151, 1195, 1181, 1182, 1198, 1226, 1250, 1183, 1199, 1227, 1251, 1229,
     1209, 1210, 1324, 1212, 1231, 1211, 1310, 1213, 1214, 1242, 1258, 1244,
     1215, 1243, 1259, 1245, 1246, 1262, 1340, 1359, 1247, 1263, 1341, 1342,
     1370, 1273, 1274, 1343, 1276, 1387, 1275, 1374, 1277, 1278, 1420, 1375,
     1391, 1279, 1421, 1422]
  , [     1401, 1402, 4314, 1404, 1447, 1403, 1548, 1405, 1406, 1450, 1436, 1452,
     1407, 1451, 1437, 1438, 1454, 1482, 1506, 1439, 1455, 1483, 1507, 1485,
     1465, 1466, 1565, 1468, 1487, 1467, 1634, 1469, 1470, 1498, 1514, 1500,
     1471, 1499, 1515, 1501, 1502, 1518, 4522, 1597, 1503, 1519, 1642, 1628,
     1599, 1529, 1530, 1629, 1532, 1646, 1531, 1676, 1533, 1534, 1699, 1677,
     1678, 1535, 1658, 1799]
  , [     1660, 1703, 1659, 1801, 1661, 1662, 1706, 1692, 1708, 1663, 1707, 1693,
     1694, 1710, 1738, 1762, 1695, 1711, 1739, 1763, 1741, 1721, 1722, 1836,
     1724, 1743, 1723, 1822, 1725, 1726, 1754, 1770, 1756, 1727, 1755, 1771,
     1757, 1758, 1774, 1852, 1871, 1759, 1775, 1853, 1854, 1882, 1785, 1786,
     1855, 1788, 1899, 1787, 1886, 1789, 1790, 1932, 1887, 1903, 1791, 1933,
     1934, 1913, 1914, 4826]
  , [     1916, 1959, 1915, 3104, 1917, 1918, 1962, 1948, 1964, 1919, 1963, 1949,
     1950, 1966, 1994, 2018, 1951, 1967, 1995, 2019, 1997, 1977, 1978, 3098,
     1980, 1999, 1979, 3099, 1981, 1982, 2010, 2026, 2012, 1983, 2011, 2027,
     2013, 2014, 2030, 3129, 3130, 2015, 2031, 3151, 3131, 5022, 2041, 2042,
     3162, 2044, 3164, 2043, 3163, 2045, 2046, 3166, 3182, 3234, 2047, 3167,
     3183, 3235, 3213, 3214]
  , [     3193, 3194, 3335, 3196, 3239, 3195, 3337, 3197, 3198, 3242, 3228, 3244,
     3199, 3243, 3229, 3230, 3246, 3274, 3298, 3231, 3247, 3275, 3299, 3277,
     3257, 3258, 3372, 3260, 3279, 3259, 3358, 3261, 3262, 3290, 3306, 3292,
     3263, 3291, 3307, 3293, 3294, 3310, 3388, 3407, 3295, 3311, 3389, 3390,
     3418, 3321, 3322, 3391, 3324, 3435, 3323, 3422, 3325, 3326, 3468, 3423,
     3439, 3327, 3469, 3470]
  , [     3449, 3450, 5338, 3452, 3495, 3451, 3596, 3453, 3454, 3498, 3484, 3500,
     3455, 3499, 3485, 3486, 3502, 3530, 3554, 3487, 3503, 3531, 3555, 3533,
     3513, 3514, 3613, 3516, 3535, 3515, 3682, 3517, 3518, 3546, 3562, 3548,
     3519, 3547, 3563, 3549, 3550, 3566, 5546, 3645, 3551, 3567, 3690, 3676,
     3647, 3577, 3578, 3677, 3580, 3694, 3579, 3724, 3581, 3582, 3747, 3725,
     3726, 3583, 3706, 3847]
  , [     3708, 3751, 3707, 3849, 3709, 3710, 3754, 3740, 3756, 3711, 3755, 3741,
     3742, 3758, 3786, 3810, 3743, 3759, 3787, 3811, 3789, 3769, 3770, 3884,
     3772, 3791, 3771, 3870, 3773, 3774, 3802, 3818, 3804, 3775, 3803, 3819,
     3805, 3806, 3822, 3900, 3919, 3807, 3823, 3901, 3902, 3930, 3833, 3834,
     3903, 3836, 3947, 3835, 3934, 3837, 3838, 3980, 3935, 3951, 3839, 3981,
     3982, 3961, 3962, 5850]
  , [     3964, 4007, 3963, 5851, 3965, 3966, 4010, 3996, 4012, 3967, 4011, 3997,
     3998, 4014, 4042, 4066, 3999, 4015, 4043, 4067, 4045, 4025, 4026, 5886,
     4028, 4047, 4027, 5887, 4029, 4030, 4058, 4074, 4060, 4031, 4059, 4075,
     4061, 4062, 4078, 6058, 6044, 4063, 4079, 6059, 6045, 6046, 4089, 4090,
     6114, 4092, 6063, 4091, 6115, 4093, 4094, 6074, 7194, 6076, 4095, 6075,
     7195, 6077, 6078, 6106]
  , [     6122, 6108, 6079, 6107, 6123, 6109, 6110, 6126, 7225, 7226, 6111, 6127,
     7247, 7227]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 590,
    maskSum lsU (getMask i) = i + 270 := by decide

theorem M_ok : ∀ i ∈ Finset.range 590,
    maskSum lsU (getMask i) = i + 270 := by
  intro i hi
  have hi' : i < 590 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 270 ≤ n → n ≤ 859 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 270), ?_⟩
  have h := M_ok (n - 270) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 270 ≤ n → n + 270 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 270 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 270 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (270 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571617
