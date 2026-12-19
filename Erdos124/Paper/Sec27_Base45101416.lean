import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 10, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 10, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `682` entries for the `13` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·203 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45101416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 10, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 203

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (10, 2), (5, 3),
   (14, 2), (4, 4), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (10, 2), (5, 3),
   (14, 2), (4, 4), (16, 2), (5, 4), (10, 3),
   (4, 5), (14, 3), (5, 5), (4, 6), (16, 3),
   (10, 4), (5, 6), (4, 7), (14, 4), (4, 8),
   (16, 4), (5, 7), (10, 5), (4, 9), (5, 8),
   (14, 5), (10, 6), (4, 10), (16, 5), (5, 9),
   (4, 11), (14, 6), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 884 + 203 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     411, 412, 435, 436, 457, 413, 414, 437, 438, 459, 415, 441,
     439, 1041, 461, 462, 443, 444, 496, 463, 473, 445, 446, 498,
     1046, 475, 447, 499, 500, 713, 477, 478, 501, 502, 715, 479,
     505, 503, 784, 717, 718, 507, 508, 752, 719, 729, 509, 510,
     754, 1084, 731, 511, 755, 756, 816, 733, 734, 757, 758, 818,
     735, 761, 759, 819]
  , [     820, 841, 763, 764, 821, 822, 843, 765, 766, 823, 1148, 845,
     767, 827, 828, 880, 847, 857, 829, 830, 882, 1165, 859, 831,
     883, 884, 897, 861, 862, 885, 886, 899, 863, 889, 887, 1204,
     901, 902, 891, 892, 905, 903, 913, 893, 894, 907, 908, 915,
     895, 1212, 909, 910, 917, 918, 944, 911, 921, 919, 945, 946,
     1268, 923, 924, 947]
  , [     948, 969, 925, 926, 949, 950, 971, 927, 953, 951, 1276, 973,
     974, 955, 956, 1008, 975, 985, 957, 958, 1010, 1340, 987, 959,
     1011, 1012, 1342, 989, 990, 1013, 1014, 1395, 991, 1017, 1015, 1374,
     1397, 1398, 1019, 1020, 1401, 1399, 2253, 1021, 1022, 1403, 1404, 1417,
     1023, 1425, 1405, 1406, 1419, 1420, 1427, 1407, 1651, 1421, 1422, 1429,
     1430, 1456, 1423, 1433]
  , [     1431, 1457, 1458, 2356, 1435, 1436, 1459, 1460, 1481, 1437, 1438, 1461,
     1462, 1483, 1439, 1465, 1463, 2364, 1485, 1486, 1467, 1468, 1520, 1487,
     1497, 1469, 1470, 1522, 2420, 1499, 1471, 1523, 1524, 1737, 1501, 1502,
     1525, 1526, 1739, 1503, 1529, 1527, 1808, 1741, 1742, 1531, 1532, 1776,
     1743, 1753, 1533, 1534, 1778, 2445, 1755, 1535, 1779, 1780, 1840, 1757,
     1758, 1781, 1782, 1842]
  , [     1759, 1785, 1783, 1843, 1844, 1865, 1787, 1788, 1845, 1846, 1867, 1789,
     1790, 1847, 2509, 1869, 1791, 1851, 1852, 1904, 1871, 1881, 1853, 1854,
     1906, 2523, 1883, 1855, 1907, 1908, 1921, 1885, 1886, 1909, 1910, 1923,
     1887, 1913, 1911, 2765, 1925, 1926, 1915, 1916, 1929, 1927, 1937, 1917,
     1918, 1931, 1932, 1939, 1919, 2804, 1933, 1934, 1941, 1942, 1968, 1935,
     1945, 1943, 1969, 1970]
  , [     2868, 1947, 1948, 1971, 1972, 1993, 1949, 1950, 1973, 1974, 1995, 1951,
     1977, 1975, 2876, 1997, 1998, 1979, 1980, 2032, 1999, 2009, 1981, 1982,
     2034, 2932, 2011, 1983, 2035, 2036, 2934, 2013, 2014, 2037, 2038, 3252,
     2015, 2041, 2039, 2940, 2953, 2951, 2043, 2044, 2942, 2955, 2956, 2045,
     2046, 3260, 2957, 2958, 2047, 2966, 2992, 2959, 2969, 2967, 2993, 2994,
     3316, 2971, 2972, 2995]
  , [     2996, 3017, 2973, 2974, 2997, 2998, 3019, 2975, 3001, 2999, 3324, 3021,
     3022, 3003, 3004, 3056, 3023, 3033, 3005, 3006, 3058, 3388, 3035, 3007,
     3059, 3060, 3390, 3037, 3038, 3061, 3062, 3443, 3039, 3065, 3063, 3422,
     3445, 3446, 3067, 3068, 3449, 3447, 6349, 3069, 3070, 3451, 3452, 3465,
     3071, 3473, 3453, 3454, 3467, 3468, 3475, 3455, 3699, 3469, 3470, 3477,
     3478, 3504, 3471, 3481]
  , [     3479, 3505, 3506, 6452, 3483, 3484, 3507, 3508, 3529, 3485, 3486, 3509,
     3510, 3531, 3487, 3513, 3511, 6460, 3533, 3534, 3515, 3516, 3568, 3535,
     3545, 3517, 3518, 3570, 6516, 3547, 3519, 3571, 3572, 3785, 3549, 3550,
     3573, 3574, 3787, 3551, 3577, 3575, 3856, 3789, 3790, 3579, 3580, 3824,
     3791, 3801, 3581, 3582, 3826, 6541, 3803, 3583, 3827, 3828, 3888, 3805,
     3806, 3829, 3830, 3890]
  , [     3807, 3833, 3831, 3891, 3892, 3913, 3835, 3836, 3893, 3894, 3915, 3837,
     3838, 3895, 6605, 3917, 3839, 3899, 3900, 3952, 3919, 3929, 3901, 3902,
     3954, 6619, 3931, 3903, 3955, 3956, 3969, 3933, 3934, 3957, 3958, 3971,
     3935, 3961, 3959, 6861, 3973, 3974, 3963, 3964, 3977, 3975, 3985, 3965,
     3966, 3979, 3980, 3987, 3967, 6900, 3981, 3982, 3989, 3990, 4016, 3983,
     3993, 3991, 4017, 4018]
  , [     6964, 3995, 3996, 4019, 4020, 4041, 3997, 3998, 4021, 4022, 4043, 3999,
     4025, 4023, 6972, 4045, 4046, 4027, 4028, 4080, 4047, 4057, 4029, 4030,
     4082, 7028, 4059, 4031, 4083, 4084, 7030, 4061, 4062, 4085, 4086, 7348,
     4063, 4089, 4087, 7036, 7049, 7047, 4091, 4092, 7038, 7051, 7052, 4093,
     4094, 7356, 7053, 7054, 4095, 7062, 7088, 7055, 7065, 7063, 7089, 7090,
     7412, 7067, 7068, 7091]
  , [     7092, 7113, 7069, 7070, 7093, 7094, 7115, 7071, 7097, 7095, 7420, 7117,
     7118, 7099, 7100, 7152, 7119, 7129, 7101, 7102, 7154, 7484, 7131, 7103,
     7155, 7156, 7486, 7133, 7134, 7157, 7158, 7539, 7135, 7161, 7159, 7518,
     7541, 7542, 7163, 7164, 7545, 7543]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 682,
    maskSum lsU (getMask i) = i + 203 := by decide

theorem M_ok : ∀ i ∈ Finset.range 682,
    maskSum lsU (getMask i) = i + 203 := by
  intro i hi
  have hi' : i < 682 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 203 ≤ n → n ≤ 884 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 203), ?_⟩
  have h := M_ok (n - 203) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 203 ≤ n → n + 203 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 203 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 203 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (203 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45101416
