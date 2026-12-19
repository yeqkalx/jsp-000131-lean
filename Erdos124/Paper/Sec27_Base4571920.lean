import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `617` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·339 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 339

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (19, 1),
   (20, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (19, 1),
   (20, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (7, 3), (19, 2), (20, 2), (5, 4),
   (4, 5), (7, 4), (5, 5), (4, 6), (19, 3),
   (20, 3), (5, 6), (4, 7), (7, 5), (4, 8),
   (5, 7), (7, 6), (19, 4), (20, 4), (4, 9),
   (5, 8), (7, 7), (4, 10), (5, 9), (19, 5),
   (20, 5), (4, 11), (7, 8), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 955 + 339 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1219, 1145, 1146, 1222, 1148, 1177, 1147, 1194, 1149, 1150, 1179, 1195,
     1181, 1151, 1198, 1234, 1205, 1183, 1199, 1230, 1251, 1207, 1238, 1231,
     1324, 1209, 1210, 1255, 1212, 1326, 1211, 1242, 1213, 1214, 1260, 1243,
     1259, 1215, 1246, 1262, 1337, 1269, 1247, 1263, 2074, 1339, 1271, 1341,
     1342, 1388, 1273, 1274, 1343, 1276, 1390, 1275, 1397, 1277, 1278, 1443,
     1429, 1399, 1279, 1546]
  , [     1475, 1401, 1402, 1478, 1404, 1433, 1403, 1450, 1405, 1406, 1435, 1451,
     1437, 1407, 1454, 1490, 1461, 1439, 1455, 1486, 1507, 1463, 1494, 1487,
     1565, 1465, 1466, 1511, 1468, 1567, 1467, 1498, 1469, 1470, 1516, 1499,
     1515, 1471, 1502, 1518, 1596, 1525, 1503, 1519, 1597, 1598, 1527, 1627,
     1643, 1599, 1529, 1530, 1675, 1532, 1631, 1531, 1699, 1533, 1534, 1679,
     2239, 1731, 1535, 1658]
  , [     1734, 1660, 1689, 1659, 1706, 1661, 1662, 1691, 1707, 1693, 1663, 1710,
     1746, 1717, 1695, 1711, 1742, 1763, 1719, 1750, 1743, 1836, 1721, 1722,
     1767, 1724, 1838, 1723, 1754, 1725, 1726, 1772, 1755, 1771, 1727, 1758,
     1774, 1849, 1781, 1759, 1775, 2479, 1851, 1783, 1853, 1854, 1900, 1785,
     1786, 1855, 1788, 1902, 1787, 1909, 1789, 1790, 1955, 1941, 1911, 1791,
     2495, 1987, 1913, 1914]
  , [     1990, 1916, 1945, 1915, 1962, 1917, 1918, 1947, 1963, 1949, 1919, 1966,
     2002, 1973, 1951, 1967, 1998, 2019, 1975, 2006, 1999, 2559, 1977, 1978,
     2023, 1980, 2683, 1979, 2010, 1981, 1982, 2028, 2011, 2027, 1983, 2014,
     2030, 2719, 2037, 2015, 2031, 2743, 2774, 2039, 2860, 2745, 2746, 2041,
     2042, 2862, 2044, 2778, 2043, 2750, 2045, 2046, 2795, 2751, 2782, 2047,
     2873, 2805, 2783, 2799]
  , [     4794, 2875, 2807, 2877, 2878, 2924, 2809, 2810, 2879, 2812, 2926, 2811,
     2933, 2813, 2814, 2979, 2965, 2935, 2815, 4923, 3011, 2937, 2938, 3014,
     2940, 2969, 2939, 2986, 2941, 2942, 2971, 2987, 2973, 2943, 2990, 3026,
     2997, 2975, 2991, 3022, 3043, 2999, 3030, 3023, 3098, 3001, 3002, 3047,
     3004, 3115, 3003, 3034, 3005, 3006, 3052, 3035, 3051, 3007, 3038, 3054,
     3158, 3061, 3039, 3055]
  , [     3130, 3175, 3063, 5163, 3131, 3162, 3065, 3066, 3180, 3068, 3179, 3067,
     3166, 3069, 3070, 3189, 3167, 3183, 3071, 3221, 3191, 3215, 5179, 3267,
     3193, 3194, 3270, 3196, 3225, 3195, 3242, 3197, 3198, 3227, 3243, 3229,
     3199, 3246, 3282, 3253, 3231, 3247, 3278, 3299, 3255, 3286, 3279, 3372,
     3257, 3258, 3303, 3260, 3374, 3259, 3290, 3261, 3262, 3308, 3291, 3307,
     3263, 3294, 3310, 3385]
  , [     3317, 3295, 3311, 5306, 3387, 3319, 3389, 3390, 3436, 3321, 3322, 3391,
     3324, 3438, 3323, 3445, 3325, 3326, 3491, 3477, 3447, 3327, 3594, 3523,
     3449, 3450, 3526, 3452, 3481, 3451, 3498, 3453, 3454, 3483, 3499, 3485,
     3455, 3502, 3538, 3509, 3487, 3503, 3534, 3555, 3511, 3542, 3535, 3613,
     3513, 3514, 3559, 3516, 3615, 3515, 3546, 3517, 3518, 3564, 3547, 3563,
     3519, 3550, 3566, 3644]
  , [     3573, 3551, 3567, 3645, 3646, 3575, 3675, 3691, 3647, 3577, 3578, 3723,
     3580, 3679, 3579, 3747, 3581, 3582, 3727, 5599, 3779, 3583, 3706, 3782,
     3708, 3737, 3707, 3754, 3709, 3710, 3739, 3755, 3741, 3711, 3758, 3794,
     3765, 3743, 3759, 3790, 3811, 3767, 3798, 3791, 3884, 3769, 3770, 3815,
     3772, 3886, 3771, 3802, 3773, 3774, 3820, 3803, 3819, 3775, 3806, 3822,
     3897, 3829, 3807, 3823]
  , [     5818, 3899, 3831, 3901, 3902, 3948, 3833, 3834, 3903, 3836, 3950, 3835,
     3957, 3837, 3838, 4003, 3989, 3959, 3839, 5947, 4035, 3961, 3962, 4038,
     3964, 3993, 3963, 4010, 3965, 3966, 3995, 4011, 3997, 3967, 4014, 4050,
     4021, 3999, 4015, 4046, 4067, 4023, 4054, 4047, 6011, 4025, 4026, 4071,
     4028, 6059, 4027, 4058, 4029, 4030, 4076, 4059, 4075, 4031, 4062, 4078,
     6102, 4085, 4063, 4079]
  , [     6074, 6119, 4087, 6779, 6075, 6106, 4089, 4090, 6124, 4092, 6123, 4091,
     6110, 4093, 4094, 6133, 6111, 6127, 4095, 6870, 6135, 6956, 6841, 6842,
     6137, 6138, 6958, 6140, 6874, 6139, 6846, 6141, 6142, 6891, 6847, 6878,
     6143, 6969, 6901, 6879, 6895]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 617,
    maskSum lsU (getMask i) = i + 339 := by decide

theorem M_ok : ∀ i ∈ Finset.range 617,
    maskSum lsU (getMask i) = i + 339 := by
  intro i hi
  have hi' : i < 617 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 339 ≤ n → n ≤ 955 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 339), ?_⟩
  have h := M_ok (n - 339) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 339 ≤ n → n + 339 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 339 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 339 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (339 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571920
