import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 10, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 10, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `700` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·178 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45101415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 10, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 178

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (14, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (5, 3),
   (14, 2), (15, 2), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (14, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (5, 3),
   (14, 2), (15, 2), (4, 4), (5, 4), (10, 3),
   (4, 5), (14, 3), (5, 5), (15, 3), (4, 6),
   (10, 4), (5, 6), (4, 7), (14, 4), (15, 4),
   (4, 8), (5, 7), (10, 5), (4, 9), (5, 8),
   (14, 5), (15, 5), (10, 6), (4, 10), (5, 9),
   (4, 11), (14, 6), (5, 10), (10, 7), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 877 + 178 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     389, 379, 380, 614, 393, 391, 381, 382, 626, 395, 396, 383,
     420, 628, 397, 398, 406, 422, 630, 399, 407, 423, 434, 1026,
     411, 412, 428, 436, 1028, 413, 414, 430, 438, 1030, 415, 431,
     439, 484, 1042, 461, 443, 444, 486, 1044, 463, 445, 446, 498,
     1046, 475, 447, 492, 500, 1063, 477, 478, 494, 502, 1068, 479,
     495, 503, 740, 800]
  , [     717, 507, 508, 742, 802, 719, 509, 510, 754, 804, 731, 511,
     748, 756, 806, 733, 734, 750, 758, 818, 735, 751, 759, 812,
     820, 1142, 763, 764, 814, 822, 4128, 765, 766, 823, 868, 4130,
     767, 827, 828, 870, 4132, 847, 829, 830, 882, 4134, 859, 831,
     876, 884, 4146, 861, 862, 878, 886, 4148, 863, 879, 887, 1204,
     4150, 901, 891, 892]
  , [     1206, 905, 903, 893, 894, 1252, 907, 908, 895, 932, 1254, 909,
     910, 918, 934, 1266, 911, 919, 935, 946, 1268, 923, 924, 940,
     948, 1270, 925, 926, 942, 950, 1324, 927, 943, 951, 996, 1326,
     973, 955, 956, 998, 1335, 975, 957, 958, 1010, 1340, 987, 959,
     1004, 1012, 1342, 989, 990, 1006, 1014, 1388, 991, 1007, 1015, 1374,
     1390, 1398, 1019, 1020]
  , [     1391, 1399, 1636, 1021, 1022, 1403, 1404, 1638, 1023, 1415, 1405, 1406,
     1650, 1419, 1420, 1407, 1444, 1652, 1421, 1422, 1430, 1446, 1654, 1423,
     1431, 1447, 1458, 4404, 1435, 1436, 1452, 1460, 4406, 1437, 1438, 1454,
     1462, 2441, 1439, 1455, 1463, 1508, 2443, 1485, 1467, 1468, 1510, 2445,
     1487, 1469, 1470, 1522, 2447, 1499, 1471, 1516, 1524, 2459, 1501, 1502,
     1518, 1526, 2461, 1503]
  , [     1519, 1527, 1764, 1824, 1741, 1531, 1532, 1766, 1826, 1743, 1533, 1534,
     1778, 1828, 1755, 1535, 1772, 1780, 1830, 1757, 1758, 1774, 1782, 1842,
     1759, 1775, 1783, 1836, 1844, 2543, 1787, 1788, 1838, 1846, 2555, 1789,
     1790, 1847, 1892, 2557, 1791, 1851, 1852, 1894, 2559, 1871, 1853, 1854,
     1906, 2782, 1883, 1855, 1900, 1908, 2799, 1885, 1886, 1902, 1910, 2811,
     1887, 1903, 1911, 4896]
  , [     2813, 1925, 1915, 1916, 4898, 1929, 1927, 1917, 1918, 4900, 1931, 1932,
     1919, 1956, 4902, 1933, 1934, 1942, 1958, 4914, 1935, 1943, 1959, 1970,
     4916, 1947, 1948, 1964, 1972, 4918, 1949, 1950, 1966, 1974, 2953, 1951,
     1967, 1975, 2020, 2955, 1997, 1979, 1980, 2022, 2957, 1999, 1981, 1982,
     2034, 2959, 2011, 1983, 2028, 2036, 2971, 2013, 2014, 2030, 2038, 2973,
     2015, 2031, 2039, 3372]
  , [     2975, 2991, 2043, 2044, 3374, 3021, 3003, 2045, 2046, 3383, 3023, 3005,
     2047, 3058, 3388, 3035, 3007, 3052, 3060, 3390, 3037, 3038, 3054, 3062,
     3436, 3039, 3055, 3063, 3422, 3438, 3446, 3067, 3068, 3439, 3447, 3684,
     3069, 3070, 3451, 3452, 3686, 3071, 3463, 3453, 3454, 3698, 3467, 3468,
     3455, 3492, 3700, 3469, 3470, 3478, 3494, 3702, 3471, 3479, 3495, 3506,
     5486, 3483, 3484, 3500]
  , [     3508, 5495, 3485, 3486, 3502, 3510, 5500, 3487, 3503, 3511, 3556, 5502,
     3533, 3515, 3516, 3558, 5540, 3535, 3517, 3518, 3570, 5542, 3547, 3519,
     3564, 3572, 5554, 3549, 3550, 3566, 3574, 5556, 3551, 3567, 3575, 3812,
     3872, 3789, 3579, 3580, 3814, 3874, 3791, 3581, 3582, 3826, 3876, 3803,
     3583, 3820, 3828, 3878, 3805, 3806, 3822, 3830, 3890, 3807, 3823, 3831,
     3884, 3892, 6557, 3835]
  , [     3836, 3886, 3894, 5920, 3837, 3838, 3895, 3940, 5922, 3839, 3899, 3900,
     3942, 5924, 3919, 3901, 3902, 3954, 5926, 3931, 3903, 3948, 3956, 5938,
     3933, 3934, 3950, 3958, 5940, 3935, 3951, 3959, 5934, 5942, 3973, 3963,
     3964, 5943, 3977, 3975, 3965, 3966, 5948, 3979, 3980, 3967, 4004, 5950,
     3981, 3982, 3990, 4006, 5996, 3983, 3991, 4007, 4018, 5998, 3995, 3996,
     4012, 4020, 6007, 3997]
  , [     3998, 4014, 4022, 6012, 3999, 4015, 4023, 4068, 6014, 4045, 4027, 4028,
     4070, 6052, 4047, 4029, 4030, 4082, 6054, 4059, 4031, 4076, 4084, 6066,
     4061, 4062, 4078, 4086, 6068, 4063, 4079, 4087, 6062, 6070, 7049, 4091,
     4092, 6071, 6116, 7051, 4093, 4094, 6076, 6118, 7053, 4095, 6077, 6078,
     6130, 7055, 6107, 6079, 6124, 6132, 7067, 6109, 6110, 6126, 6134, 7069,
     6111, 6127, 6135, 7468]
  , [     7071, 7087, 6139, 6140, 7470, 7117, 7099, 6141, 6142, 7479, 7119, 7101,
     6143, 7154, 7484, 7131, 7103, 7148, 7156, 7486, 7133, 7134, 7150, 7158,
     7532, 7135, 7151, 7159, 7518, 7534, 7542, 7163, 7164, 7535, 7543, 7780,
     7165, 7166, 7547, 7548, 7782, 7167, 7559, 7549, 7550, 7794, 7563, 7564,
     7551, 7588, 7796, 7565, 7566, 7574, 7590, 7798, 7567, 7575, 7591, 7602]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 700,
    maskSum lsU (getMask i) = i + 178 := by decide

theorem M_ok : ∀ i ∈ Finset.range 700,
    maskSum lsU (getMask i) = i + 178 := by
  intro i hi
  have hi' : i < 700 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 178 ≤ n → n ≤ 877 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 178), ?_⟩
  have h := M_ok (n - 178) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 178 ≤ n → n + 178 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 178 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 178 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (178 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45101415
