import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 20, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 20, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `692` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·324 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4572025

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 20, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 324

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (25, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (20, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (20, 1),
   (5, 2), (25, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (20, 2), (5, 4), (25, 2),
   (4, 5), (7, 4), (5, 5), (4, 6), (20, 3),
   (5, 6), (25, 3), (4, 7), (7, 5), (4, 8),
   (5, 7), (7, 6), (20, 4), (4, 9), (5, 8),
   (25, 4), (7, 7), (4, 10), (5, 9), (20, 5),
   (4, 11), (7, 8), (5, 10), (25, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 1015 + 324 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1015, 1161, 1083, 1130, 1017, 1018, 1137, 1020, 1165, 1019, 1134, 1021,
     1022, 1141, 1135, 1187, 1023, 1175, 1143, 1292, 1297, 1177, 1145, 1146,
     1180, 1148, 1179, 1147, 1181, 1149, 1150, 1195, 1303, 1183, 1151, 1203,
     1250, 1205, 1199, 1308, 1251, 1307, 1207, 1254, 1310, 1329, 1209, 1210,
     1311, 1212, 1331, 1211, 1258, 1213, 1214, 1265, 1259, 1335, 1215, 1262,
     1267, 1337, 1269, 1263]
  , [     1340, 1417, 1339, 1271, 1341, 1342, 1393, 1273, 1274, 1343, 1276, 1395,
     1275, 1397, 1277, 1278, 1548, 1431, 1399, 1279, 1549, 1433, 1401, 1402,
     1436, 1404, 1435, 1403, 1437, 1405, 1406, 1451, 2111, 1439, 1407, 1459,
     1506, 1461, 1455, 1578, 1507, 1566, 1463, 1510, 2201, 1567, 1465, 1466,
     1634, 1468, 1583, 1467, 1514, 1469, 1470, 1521, 1515, 1792, 1471, 1518,
     1523, 1596, 1525, 1519]
  , [     1642, 1597, 1598, 1527, 1643, 1677, 1599, 1529, 1530, 1685, 1532, 1647,
     1531, 1801, 1533, 1534, 1804, 1809, 1689, 1535, 1658, 1692, 1660, 1691,
     1659, 1693, 1661, 1662, 1707, 1815, 1695, 1663, 1715, 1762, 1717, 1711,
     1820, 1763, 1819, 1719, 1766, 1822, 1841, 1721, 1722, 1823, 1724, 1843,
     1723, 1770, 1725, 1726, 1777, 1771, 1847, 1727, 1774, 1779, 1849, 1781,
     1775, 1852, 1929, 1851]
  , [     1783, 1853, 1854, 1905, 1785, 1786, 1855, 1788, 1907, 1787, 1909, 1789,
     1790, 2494, 1943, 1911, 1791, 2495, 1945, 1913, 1914, 1948, 1916, 1947,
     1915, 1949, 1917, 1918, 1963, 2623, 1951, 1919, 1971, 2018, 1973, 1967,
     2825, 2019, 2558, 1975, 2022, 2713, 2559, 1977, 1978, 2684, 1980, 2683,
     1979, 2026, 1981, 1982, 2033, 2027, 2687, 1983, 2030, 2035, 2735, 2037,
     2031, 2843, 2743, 2790]
  , [     2039, 2865, 2745, 2746, 2041, 2042, 2867, 2044, 2794, 2043, 2750, 2045,
     2046, 2871, 2751, 2798, 2047, 2873, 2805, 2799, 2876, 2953, 2875, 2807,
     2877, 2878, 2929, 2809, 2810, 2879, 2812, 2931, 2811, 2933, 2813, 2814,
     4730, 2967, 2935, 2815, 3082, 2969, 2937, 2938, 2972, 2940, 2971, 2939,
     2973, 2941, 2942, 2987, 4892, 2975, 2943, 2995, 3042, 2997, 2991, 3097,
     3043, 4895, 2999, 3046]
  , [     3099, 3114, 3001, 3002, 3121, 3004, 4919, 3003, 3050, 3005, 3006, 3057,
     3051, 3203, 3007, 3054, 3059, 3174, 3061, 3055, 3129, 3130, 4927, 3063,
     3209, 3131, 3178, 3065, 3066, 3185, 3068, 3213, 3067, 3182, 3069, 3070,
     3189, 3183, 3235, 3071, 3223, 3191, 3340, 3345, 3225, 3193, 3194, 3228,
     3196, 3227, 3195, 3229, 3197, 3198, 3243, 3351, 3231, 3199, 3251, 3298,
     3253, 3247, 3356, 3299]
  , [     3355, 3255, 3302, 3358, 3377, 3257, 3258, 3359, 3260, 3379, 3259, 3306,
     3261, 3262, 3313, 3307, 3383, 3263, 3310, 3315, 3385, 3317, 3311, 3388,
     3465, 3387, 3319, 3389, 3390, 3441, 3321, 3322, 3391, 3324, 3443, 3323,
     3445, 3325, 3326, 3596, 3479, 3447, 3327, 3597, 3481, 3449, 3450, 3484,
     3452, 3483, 3451, 3485, 3453, 3454, 3499, 5404, 3487, 3455, 3507, 3554,
     3509, 3503, 3626, 3555]
  , [     3614, 3511, 3558, 5307, 3615, 3513, 3514, 3682, 3516, 3631, 3515, 3562,
     3517, 3518, 3569, 3563, 3840, 3519, 3566, 3571, 3644, 3573, 3567, 3690,
     3645, 3646, 3575, 3691, 3725, 3647, 3577, 3578, 3733, 3580, 3695, 3579,
     3849, 3581, 3582, 3852, 3857, 3737, 3583, 3706, 3740, 3708, 3739, 3707,
     3741, 3709, 3710, 3755, 3863, 3743, 3711, 3763, 3810, 3765, 3759, 3868,
     3811, 3867, 3767, 3814]
  , [     3870, 3889, 3769, 3770, 3871, 3772, 3891, 3771, 3818, 3773, 3774, 3825,
     3819, 3895, 3775, 3822, 3827, 3897, 3829, 3823, 3900, 3977, 3899, 3831,
     3901, 3902, 3953, 3833, 3834, 3903, 3836, 3955, 3835, 3957, 3837, 3838,
     5754, 3991, 3959, 3839, 5755, 3993, 3961, 3962, 3996, 3964, 3995, 3963,
     3997, 3965, 3966, 4011, 5916, 3999, 3967, 4019, 4066, 4021, 4015, 5817,
     4067, 5919, 4023, 4070]
  , [     5819, 5866, 4025, 4026, 5873, 4028, 5943, 4027, 4074, 4029, 4030, 4081,
     4075, 5948, 4031, 4078, 4083, 5949, 4085, 4079, 5881, 5882, 5951, 4087,
     6003, 5883, 6005, 4089, 4090, 6590, 4092, 6007, 4091, 6591, 4093, 4094,
     6010, 6044, 6012, 4095, 6011, 6045, 6013, 6014, 6059, 6719, 6047, 6015,
     6067, 6114, 6069, 6063, 6921, 6115, 6654, 6071, 6118, 6809, 6655, 6073,
     6074, 6780, 6076, 6779]
  , [     6075, 6122, 6077, 6078, 6129, 6123, 6783, 6079, 6126, 6131, 6831, 6133,
     6127, 6939, 6839, 6886, 6135, 6961, 6841, 6842, 6137, 6138, 6963, 6140,
     6890, 6139, 6846, 6141, 6142, 6967, 6847, 6894, 6143, 6969, 6901, 6895,
     6972, 7049, 6971, 6903, 6973, 6974, 7025, 6905, 6906, 6975, 6908, 7027,
     6907, 7029, 6909, 6910]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 692,
    maskSum lsU (getMask i) = i + 324 := by decide

theorem M_ok : ∀ i ∈ Finset.range 692,
    maskSum lsU (getMask i) = i + 324 := by
  intro i hi
  have hi' : i < 692 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 324 ≤ n → n ≤ 1015 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 324), ?_⟩
  have h := M_ok (n - 324) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 324 ≤ n → n + 324 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 324 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 324 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (324 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4572025
