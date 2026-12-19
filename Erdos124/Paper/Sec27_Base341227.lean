import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `741` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·73 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341227

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 73

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (3, 3), (27, 1), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (3, 3), (27, 1), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4), (3, 6), (27, 2), (4, 5),
   (12, 3), (3, 7), (4, 6), (3, 8), (4, 7),
   (3, 9), (27, 3), (12, 4), (3, 10), (4, 8),
   (3, 11), (12, 5), (4, 9), (3, 12), (27, 4),
   (4, 10), (3, 13), (12, 6), (4, 11), (3, 14),
   (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 813 + 73 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     107, 114, 108, 133, 115, 109, 110, 135, 256, 111, 118, 146,
     121, 119, 147, 141, 123, 260, 124, 143, 150, 125, 126, 151,
     263, 127, 155, 164, 156, 268, 165, 157, 158, 169, 167, 159,
     271, 171, 178, 172, 279, 179, 173, 174, 292, 224, 175, 182,
     225, 185, 183, 295, 227, 187, 228, 188, 300, 229, 189, 190,
     233, 231, 191, 303]
  , [     235, 242, 236, 311, 243, 237, 238, 356, 316, 239, 246, 317,
     249, 247, 359, 319, 251, 363, 252, 364, 389, 253, 254, 366,
     391, 255, 367, 374, 402, 377, 375, 403, 397, 379, 544, 380,
     399, 406, 381, 382, 407, 547, 383, 411, 420, 412, 549, 421,
     413, 414, 425, 423, 415, 555, 427, 434, 428, 563, 435, 429,
     430, 608, 480, 431]
  , [     438, 481, 441, 439, 611, 483, 443, 484, 444, 613, 485, 445,
     446, 489, 487, 447, 619, 491, 498, 492, 627, 499, 493, 494,
     768, 623, 495, 502, 633, 505, 503, 653, 635, 507, 636, 508,
     662, 637, 509, 510, 775, 639, 511, 676, 668, 780, 677, 669,
     670, 681, 679, 671, 783, 683, 690, 684, 791, 691, 685, 686,
     804, 736, 687, 694]
  , [     737, 697, 695, 807, 739, 699, 740, 700, 812, 741, 701, 702,
     745, 743, 703, 815, 747, 754, 748, 823, 755, 749, 750, 868,
     828, 751, 758, 829, 761, 759, 871, 831, 763, 875, 764, 876,
     901, 765, 766, 878, 903, 767, 879, 886, 914, 889, 887, 915,
     909, 891, 2103, 892, 911, 918, 893, 894, 919, 1134, 895, 923,
     932, 924, 1170, 933]
  , [     925, 926, 937, 935, 927, 1148, 939, 946, 940, 1150, 947, 941,
     942, 1179, 992, 943, 950, 993, 953, 951, 1193, 995, 955, 996,
     956, 1202, 997, 957, 958, 1001, 999, 959, 1248, 1003, 1010, 1004,
     1209, 1011, 1005, 1006, 1211, 1252, 1007, 1014, 1253, 1017, 1015, 1257,
     1255, 1019, 1327, 1020, 1266, 1260, 1021, 1022, 1261, 1262, 1023, 1340,
     1263, 1270, 1341, 1273]
  , [     1271, 1383, 1343, 1275, 1387, 1276, 1388, 1413, 1277, 1278, 1390, 1415,
     1279, 1391, 1398, 1426, 1401, 1399, 1427, 1421, 1403, 1568, 1404, 1423,
     1430, 1405, 1406, 1431, 1571, 1407, 1435, 1444, 1436, 1573, 1445, 1437,
     1438, 1449, 1447, 1439, 1579, 1451, 1458, 1452, 1587, 1459, 1453, 1454,
     1632, 1504, 1455, 1462, 1505, 1465, 1463, 1635, 1507, 1467, 1508, 1468,
     1637, 1509, 1469, 1470]
  , [     1513, 1511, 1471, 1643, 1515, 1522, 1516, 1651, 1523, 1517, 1518, 1792,
     1647, 1519, 1526, 1657, 1529, 1527, 1677, 1659, 1531, 1660, 1532, 1686,
     1661, 1533, 1534, 1799, 1663, 1535, 1700, 1692, 1804, 1701, 1693, 1694,
     1705, 1703, 1695, 1807, 1707, 1714, 1708, 1815, 1715, 1709, 1710, 1828,
     1760, 1711, 1718, 1761, 1721, 1719, 1831, 1763, 1723, 1764, 1724, 1836,
     1765, 1725, 1726, 1769]
  , [     1767, 1727, 1839, 1771, 1778, 1772, 1847, 1779, 1773, 1774, 1892, 1852,
     1775, 1782, 1853, 1785, 1783, 1895, 1855, 1787, 1899, 1788, 1900, 1925,
     1789, 1790, 1902, 1927, 1791, 1903, 1910, 1938, 1913, 1911, 1939, 1933,
     1915, 2813, 1916, 1935, 1942, 1917, 1918, 1943, 2962, 1919, 1947, 1956,
     1948, 2939, 1957, 1949, 1950, 1961, 1959, 1951, 2967, 1963, 1970, 1964,
     2980, 1971, 1965, 1966]
  , [     2973, 2016, 1967, 1974, 2017, 1977, 1975, 2994, 2019, 1979, 2020, 1980,
     2990, 2021, 1981, 1982, 2025, 2023, 1983, 2999, 2027, 2034, 2028, 3044,
     2035, 2029, 2030, 3005, 3006, 2031, 2038, 3007, 2041, 2039, 3058, 3052,
     2043, 3059, 2044, 3054, 3259, 2045, 2046, 3062, 3301, 2047, 3063, 3305,
     3303, 3067, 3375, 3068, 3314, 3308, 3069, 3070, 3309, 3310, 3071, 3388,
     3311, 3318, 3389, 3321]
  , [     3319, 3431, 3391, 3323, 3435, 3324, 3436, 3461, 3325, 3326, 3438, 3463,
     3327, 3439, 3446, 3474, 3449, 3447, 3475, 3469, 3451, 3616, 3452, 3471,
     3478, 3453, 3454, 3479, 3619, 3455, 3483, 3492, 3484, 3621, 3493, 3485,
     3486, 3497, 3495, 3487, 3627, 3499, 3506, 3500, 3635, 3507, 3501, 3502,
     3680, 3552, 3503, 3510, 3553, 3513, 3511, 3683, 3555, 3515, 3556, 3516,
     3685, 3557, 3517, 3518]
  , [     3561, 3559, 3519, 3691, 3563, 3570, 3564, 3699, 3571, 3565, 3566, 3840,
     3695, 3567, 3574, 3705, 3577, 3575, 3725, 3707, 3579, 3708, 3580, 3734,
     3709, 3581, 3582, 3847, 3711, 3583, 3748, 3740, 3852, 3749, 3741, 3742,
     3753, 3751, 3743, 3855, 3755, 3762, 3756, 3863, 3763, 3757, 3758, 3876,
     3808, 3759, 3766, 3809, 3769, 3767, 3879, 3811, 3771, 3812, 3772, 3884,
     3813, 3773, 3774, 3817]
  , [     3815, 3775, 3887, 3819, 3826, 3820, 3895, 3827, 3821, 3822, 3940, 3900,
     3823, 3830, 3901, 3833, 3831, 3943, 3903, 3835, 3947, 3836, 3948, 3973,
     3837, 3838, 3950, 3975, 3839, 3951, 3958, 3986, 3961, 3959, 3987, 3981,
     3963]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 741,
    maskSum lsU (getMask i) = i + 73 := by decide

theorem M_ok : ∀ i ∈ Finset.range 741,
    maskSum lsU (getMask i) = i + 73 := by
  intro i hi
  have hi' : i < 741 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 73 ≤ n → n ≤ 813 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 73), ?_⟩
  have h := M_ok (n - 73) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 73 ≤ n → n + 73 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 73 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 73 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (73 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341227
