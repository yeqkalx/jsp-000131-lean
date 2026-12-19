import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 26, 28, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 26, 28, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `737` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base34262829

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 26, 28, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (26, 1),
   (3, 3), (28, 1), (29, 1), (4, 3), (3, 4),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (26, 1),
   (3, 3), (28, 1), (29, 1), (4, 3), (3, 4),
   (3, 5), (4, 4), (26, 2), (3, 6), (28, 2),
   (29, 2), (4, 5), (3, 7), (4, 6), (3, 8),
   (4, 7), (26, 3), (3, 9), (28, 3), (29, 3),
   (3, 10), (4, 8), (3, 11), (4, 9), (26, 4),
   (3, 12), (28, 4), (29, 4), (4, 10), (3, 13),
   (4, 11), (3, 14), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 761 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     12, 16, 32, 13, 14, 18, 34, 15, 19, 35, 20, 36,
     68, 21, 22, 38, 70, 23, 39, 71, 25, 26, 42, 74,
     27, 43, 28, 44, 48, 29, 30, 46, 50, 31, 47, 51,
     83, 52, 84, 100, 53, 54, 86, 102, 55, 87, 103, 57,
     58, 90, 106, 59, 91, 60, 92, 108, 61, 62, 94, 110,
     63, 95, 111, 115]
  , [     179, 116, 180, 212, 117, 118, 182, 214, 119, 183, 215, 121,
     122, 186, 218, 123, 187, 124, 188, 220, 125, 126, 190, 222,
     127, 191, 223, 239, 243, 285, 244, 302, 306, 245, 246, 307,
     339, 247, 340, 356, 249, 250, 342, 358, 251, 343, 252, 313,
     314, 253, 254, 315, 347, 255, 348, 364, 317, 318, 350, 366,
     319, 351, 367, 371]
  , [     435, 372, 436, 468, 373, 374, 438, 470, 375, 439, 471, 377,
     378, 442, 474, 379, 443, 380, 444, 476, 381, 382, 446, 478,
     383, 447, 479, 495, 499, 634, 500, 730, 635, 501, 502, 700,
     732, 503, 638, 702, 505, 506, 703, 735, 507, 755, 508, 756,
     814, 509, 510, 758, 819, 511, 759, 852, 868, 761, 762, 854,
     870, 763, 855, 764]
  , [     825, 826, 765, 766, 827, 859, 767, 860, 876, 829, 830, 862,
     878, 831, 863, 879, 883, 947, 884, 948, 980, 885, 886, 950,
     982, 887, 951, 983, 889, 890, 954, 986, 891, 955, 892, 956,
     988, 893, 894, 958, 990, 895, 959, 991, 1007, 1011, 1034, 1012,
     2052, 1035, 1013, 1014, 1040, 1056, 1015, 1038, 1042, 1017, 1018, 1043,
     1059, 1019, 1060, 1020]
  , [     1045, 1046, 1021, 1022, 1047, 1063, 1023, 1049, 1050, 1066, 1098, 1051,
     1067, 1052, 1068, 1072, 1053, 1054, 1070, 1074, 1055, 1071, 1075, 1107,
     1076, 1108, 1124, 1077, 1078, 1110, 1126, 1079, 1111, 1127, 1081, 1082,
     1114, 1130, 1083, 1115, 1084, 1116, 1132, 1085, 1086, 1118, 1134, 1087,
     1119, 1135, 1139, 1203, 1140, 1204, 1236, 1141, 1142, 1206, 1238, 1143,
     1207, 1239, 1145, 1146]
  , [     1210, 1242, 1147, 1211, 1148, 1212, 1244, 1149, 1150, 1214, 1246, 1151,
     1215, 1247, 1263, 1267, 1309, 1268, 1326, 1330, 1269, 1270, 1331, 1363,
     1271, 1364, 1380, 1273, 1274, 1366, 1382, 1275, 1367, 1276, 1337, 1338,
     1277, 1278, 1339, 1371, 1279, 1372, 1388, 1341, 1342, 1374, 1390, 1343,
     1375, 1391, 1395, 1459, 1396, 1460, 1492, 1397, 1398, 1462, 1494, 1399,
     1463, 1495, 1401, 1402]
  , [     1466, 1498, 1403, 1467, 1404, 1468, 1500, 1405, 1406, 1470, 1502, 1407,
     1471, 1503, 1519, 1523, 1658, 1524, 1754, 1659, 1525, 1526, 1724, 1756,
     1527, 1662, 1726, 1529, 1530, 1727, 1759, 1531, 1779, 1532, 1780, 1838,
     1533, 1534, 1782, 1843, 1535, 1783, 1876, 1892, 1785, 1786, 1878, 1894,
     1787, 1879, 1788, 1849, 1850, 1789, 1790, 1851, 1883, 1791, 1884, 1900,
     1853, 1854, 1886, 1902]
  , [     1855, 1887, 1903, 1907, 1971, 1908, 1972, 2004, 1909, 1910, 1974, 2006,
     1911, 1975, 2007, 1913, 1914, 1978, 2010, 1915, 1979, 1916, 1980, 2012,
     1917, 1918, 1982, 2014, 1919, 1983, 2015, 2031, 2035, 3003, 2036, 3004,
     3036, 2037, 2038, 3006, 3038, 2039, 3007, 3039, 2041, 2042, 3082, 3060,
     2043, 3083, 2044, 3062, 3088, 2045, 2046, 3086, 3090, 2047, 3066, 3091,
     3107, 3067, 3108, 3068]
  , [     3093, 3094, 3069, 3070, 3095, 3111, 3071, 3097, 3098, 3114, 3146, 3099,
     3115, 3100, 3116, 3120, 3101, 3102, 3118, 3122, 3103, 3119, 3123, 3155,
     3124, 3156, 3172, 3125, 3126, 3158, 3174, 3127, 3159, 3175, 3129, 3130,
     3162, 3178, 3131, 3163, 3132, 3164, 3180, 3133, 3134, 3166, 3182, 3135,
     3167, 3183, 3187, 3251, 3188, 3252, 3284, 3189, 3190, 3254, 3286, 3191,
     3255, 3287, 3193, 3194]
  , [     3258, 3290, 3195, 3259, 3196, 3260, 3292, 3197, 3198, 3262, 3294, 3199,
     3263, 3295, 3311, 3315, 3357, 3316, 3374, 3378, 3317, 3318, 3379, 3411,
     3319, 3412, 3428, 3321, 3322, 3414, 3430, 3323, 3415, 3324, 3385, 3386,
     3325, 3326, 3387, 3419, 3327, 3420, 3436, 3389, 3390, 3422, 3438, 3391,
     3423, 3439, 3443, 3507, 3444, 3508, 3540, 3445, 3446, 3510, 3542, 3447,
     3511, 3543, 3449, 3450]
  , [     3514, 3546, 3451, 3515, 3452, 3516, 3548, 3453, 3454, 3518, 3550, 3455,
     3519, 3551, 3567, 3571, 3706, 3572, 3802, 3707, 3573, 3574, 3772, 3804,
     3575, 3710, 3774, 3577, 3578, 3775, 3807, 3579, 3827, 3580, 3828, 3886,
     3581, 3582, 3830, 3891, 3583, 3831, 3924, 3940, 3833, 3834, 3926, 3942,
     3835, 3927, 3836, 3897, 3898, 3837, 3838, 3899, 3931, 3839, 3932, 3948,
     3901, 3902, 3934, 3950]
  , [     3903, 3935, 3951, 3955, 4019, 3956, 4020, 4052, 3957, 3958, 4022, 4054,
     3959, 4023, 4055, 3961, 3962, 4026, 4058, 3963, 4027, 3964, 4028, 4060,
     3965, 3966, 4030, 4062, 3967, 4031, 4063, 4079, 4083]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 737,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 737,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 737 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 761 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 25), ?_⟩
  have h := M_ok (n - 25) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 25 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 25 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (25 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base34262829
