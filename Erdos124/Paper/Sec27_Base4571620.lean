import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 16, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 16, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `539` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·324 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571620

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 16, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 324

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (16, 1),
   (20, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (16, 2), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (16, 1),
   (20, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (16, 2), (7, 3), (20, 2), (5, 4),
   (4, 5), (7, 4), (5, 5), (4, 6), (16, 3),
   (20, 3), (5, 6), (4, 7), (7, 5), (4, 8),
   (16, 4), (5, 7), (7, 6), (20, 4), (4, 9),
   (5, 8), (7, 7), (4, 10), (16, 5), (5, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 862 + 324 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     1019, 1118, 1021, 1022, 1133, 1119, 1163, 1023, 1165, 1135, 1187, 1218,
     1189, 1145, 1146, 1219, 1148, 1177, 1147, 1292, 1149, 1150, 1179, 1293,
     1181, 1151, 1195, 1226, 1197, 1183, 1249, 1227, 1305, 1199, 1230, 1251,
     1321, 1209, 1210, 1309, 1212, 1323, 1211, 1242, 1213, 1214, 1257, 1243,
     1327, 1215, 1246, 1259, 1337, 1261, 1247, 1340, 1413, 1339, 1263, 1341,
     1342, 1385, 1273, 1274]
  , [     1343, 1276, 1387, 1275, 1389, 1277, 1278, 4143, 1421, 1391, 1279, 1474,
     1445, 1401, 1402, 1475, 1404, 1433, 1403, 4158, 1405, 1406, 1435, 1602,
     1437, 1407, 1451, 1482, 1453, 1439, 1505, 1483, 1564, 1455, 1486, 1507,
     1565, 1465, 1466, 1610, 1468, 1567, 1467, 1498, 1469, 1470, 1513, 1499,
     4223, 1471, 1502, 1515, 1596, 1517, 1503, 1626, 1597, 1598, 1519, 1627,
     4281, 1599, 1529, 1530]
  , [     1796, 1532, 1631, 1531, 1797, 1533, 1534, 1699, 1730, 1701, 1535, 1658,
     1731, 1660, 1689, 1659, 1804, 1661, 1662, 1691, 1805, 1693, 1663, 1707,
     1738, 1709, 1695, 1761, 1739, 1817, 1711, 1742, 1763, 1833, 1721, 1722,
     1821, 1724, 1835, 1723, 1754, 1725, 1726, 1769, 1755, 1839, 1727, 1758,
     1771, 1849, 1773, 1759, 1852, 1925, 1851, 1775, 1853, 1854, 1897, 1785,
     1786, 1855, 1788, 1899]
  , [     1787, 1901, 1789, 1790, 4542, 1933, 1903, 1791, 1986, 1957, 1913, 1914,
     1987, 1916, 1945, 1915, 3081, 1917, 1918, 1947, 3105, 1949, 1919, 1963,
     1994, 1965, 1951, 2017, 1995, 4606, 1967, 1998, 2019, 3098, 1977, 1978,
     3113, 1980, 4731, 1979, 2010, 1981, 1982, 2025, 2011, 3169, 1983, 2014,
     2027, 3150, 2029, 2015, 3129, 3130, 3203, 2031, 3205, 3131, 3162, 2041,
     2042, 3177, 2044, 4826]
  , [     2043, 3166, 2045, 2046, 3181, 3167, 3211, 2047, 3213, 3183, 3235, 3266,
     3237, 3193, 3194, 3267, 3196, 3225, 3195, 3340, 3197, 3198, 3227, 3341,
     3229, 3199, 3243, 3274, 3245, 3231, 3297, 3275, 3353, 3247, 3278, 3299,
     3369, 3257, 3258, 3357, 3260, 3371, 3259, 3290, 3261, 3262, 3305, 3291,
     3375, 3263, 3294, 3307, 3385, 3309, 3295, 3388, 3461, 3387, 3311, 3389,
     3390, 3433, 3321, 3322]
  , [     3391, 3324, 3435, 3323, 3437, 3325, 3326, 5099, 3469, 3439, 3327, 3522,
     3493, 3449, 3450, 3523, 3452, 3481, 3451, 5114, 3453, 3454, 3483, 3650,
     3485, 3455, 3499, 3530, 3501, 3487, 3553, 3531, 3612, 3503, 3534, 3555,
     3613, 3513, 3514, 3658, 3516, 3615, 3515, 3546, 3517, 3518, 3561, 3547,
     5247, 3519, 3550, 3563, 3644, 3565, 3551, 3674, 3645, 3646, 3567, 3675,
     5305, 3647, 3577, 3578]
  , [     3844, 3580, 3679, 3579, 3845, 3581, 3582, 3747, 3778, 3749, 3583, 3706,
     3779, 3708, 3737, 3707, 3852, 3709, 3710, 3739, 3853, 3741, 3711, 3755,
     3786, 3757, 3743, 3809, 3787, 3865, 3759, 3790, 3811, 3881, 3769, 3770,
     3869, 3772, 3883, 3771, 3802, 3773, 3774, 3817, 3803, 3887, 3775, 3806,
     3819, 3897, 3821, 3807, 3900, 3973, 3899, 3823, 3901, 3902, 3945, 3833,
     3834, 3903, 3836, 3947]
  , [     3835, 3949, 3837, 3838, 5566, 3981, 3951, 3839, 4034, 4005, 3961, 3962,
     4035, 3964, 3993, 3963, 5694, 3965, 3966, 3995, 5695, 3997, 3967, 4011,
     4042, 4013, 3999, 4065, 4043, 5630, 4015, 4046, 4067, 5631, 4025, 4026,
     5756, 4028, 5755, 4027, 4058, 4029, 4030, 4073, 4059, 5759, 4031, 4062,
     4075, 5791, 4077, 4063, 5913, 5807, 5838, 4079, 5929, 5817, 5818, 4089,
     4090, 5931, 4092, 5850]
  , [     4091, 5822, 4093, 4094, 5935, 5823, 5854, 4095, 5945, 5869, 5855, 5948,
     6021, 5947, 5871, 5949, 5950, 5993, 5881, 5882, 5951, 5884, 5995, 5883,
     5997, 5885, 5886]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 539,
    maskSum lsU (getMask i) = i + 324 := by decide

theorem M_ok : ∀ i ∈ Finset.range 539,
    maskSum lsU (getMask i) = i + 324 := by
  intro i hi
  have hi' : i < 539 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 324 ≤ n → n ≤ 862 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base4571620
