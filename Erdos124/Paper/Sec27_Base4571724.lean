import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 17, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 17, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `544` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·169 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571724

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 17, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 169

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (17, 1),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (17, 1),
   (24, 1), (5, 2), (7, 2), (4, 3), (5, 3),
   (4, 4), (17, 2), (7, 3), (24, 2), (5, 4),
   (4, 5), (7, 4), (5, 5), (4, 6), (17, 3),
   (24, 3), (5, 6), (4, 7), (7, 5), (4, 8),
   (5, 7), (17, 4), (7, 6), (4, 9), (24, 4),
   (5, 8), (7, 7), (4, 10), (17, 5), (5, 9),
   (4, 11), (7, 8), (24, 5), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 712 + 169 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     431, 439, 471, 556, 485, 441, 442, 474, 444, 476, 443, 475,
     445, 446, 478, 498, 492, 447, 479, 499, 493, 494, 502, 603,
     573, 495, 503, 626, 620, 575, 505, 506, 621, 508, 630, 507,
     676, 509, 510, 707, 677, 678, 511, 634, 788, 636, 688, 635,
     782, 637, 638, 690, 684, 692, 639, 691, 685, 686, 694, 726,
     796, 687, 695, 727]
  , [     797, 741, 697, 698, 730, 700, 732, 699, 731, 701, 702, 734,
     754, 748, 703, 735, 755, 749, 750, 758, 828, 860, 751, 759,
     829, 830, 862, 761, 762, 831, 764, 883, 763, 878, 765, 766,
     932, 879, 887, 767, 933, 934, 889, 890, 1034, 892, 944, 891,
     1035, 893, 894, 946, 940, 948, 895, 947, 941, 942, 950, 982,
     1049, 943, 951, 983]
  , [     1072, 997, 953, 954, 986, 956, 988, 955, 987, 957, 958, 990,
     1010, 1004, 959, 991, 1011, 1005, 1006, 1014, 1081, 1082, 1007, 1015,
     1116, 1083, 1115, 1017, 1018, 1118, 1020, 1132, 1019, 1119, 1021, 1022,
     1134, 1142, 1218, 1023, 1135, 1143, 1219, 1189, 1190, 1145, 1146, 1300,
     1148, 1200, 1147, 1294, 1149, 1150, 1202, 1196, 1204, 1151, 1203, 1197,
     1198, 1206, 1238, 1308]
  , [     1199, 1207, 1239, 1309, 1253, 1209, 1210, 1242, 1212, 1244, 1211, 1243,
     1213, 1214, 1246, 1266, 1260, 1215, 1247, 1267, 1261, 1262, 1270, 1340,
     1372, 1263, 1271, 1341, 1342, 1374, 1273, 1274, 1343, 1276, 1395, 1275,
     1390, 1277, 1278, 1444, 1391, 1399, 1279, 1445, 1446, 1401, 1402, 1549,
     1404, 1456, 1403, 1572, 1405, 1406, 1458, 1452, 1460, 1407, 1459, 1453,
     1454, 1462, 1494, 2297]
  , [     1455, 1463, 1495, 1580, 1509, 1465, 1466, 1498, 1468, 1500, 1467, 1499,
     1469, 1470, 1502, 1522, 1516, 1471, 1503, 1523, 1517, 1518, 1526, 1627,
     1597, 1519, 1527, 1650, 1644, 1599, 1529, 1530, 1645, 1532, 1654, 1531,
     1700, 1533, 1534, 1731, 1701, 1702, 1535, 1658, 1812, 1660, 1712, 1659,
     1806, 1661, 1662, 1714, 1708, 1716, 1663, 1715, 1709, 1710, 1718, 1750,
     1820, 1711, 1719, 1751]
  , [     1821, 1765, 1721, 1722, 1754, 1724, 1756, 1723, 1755, 1725, 1726, 1758,
     1778, 1772, 1727, 1759, 1779, 1773, 1774, 1782, 1852, 1884, 1775, 1783,
     1853, 1854, 1886, 1785, 1786, 1855, 1788, 1907, 1787, 1902, 1789, 1790,
     1956, 1903, 1911, 1791, 1957, 1958, 1913, 1914, 2782, 1916, 1968, 1915,
     2783, 1917, 1918, 1970, 1964, 1972, 1919, 1971, 1965, 1966, 1974, 2006,
     2809, 1967, 1975, 2007]
  , [     2931, 2021, 1977, 1978, 2010, 1980, 2012, 1979, 2011, 1981, 1982, 2014,
     2034, 2028, 1983, 2015, 2035, 2029, 2030, 2038, 2994, 2988, 2031, 2039,
     2995, 2989, 2990, 2041, 2042, 3097, 2044, 2999, 2043, 3120, 2045, 2046,
     3002, 3034, 3004, 2047, 3003, 3035, 3005, 3006, 3038, 3058, 3052, 3007,
     3039, 3059, 3053, 3054, 3062, 3129, 3130, 3055, 3063, 3164, 3131, 3163,
     3065, 3066, 3166, 3068]
  , [     3180, 3067, 3167, 3069, 3070, 3182, 3190, 3266, 3071, 3183, 3191, 3267,
     3237, 3238, 3193, 3194, 3348, 3196, 3248, 3195, 3342, 3197, 3198, 3250,
     3244, 3252, 3199, 3251, 3245, 3246, 3254, 3286, 3356, 3247, 3255, 3287,
     3357, 3301, 3257, 3258, 3290, 3260, 3292, 3259, 3291, 3261, 3262, 3294,
     3314, 3308, 3263, 3295, 3315, 3309, 3310, 3318, 3388, 3420, 3311, 3319,
     3389, 3390, 3422, 3321]
  , [     3322, 3391, 3324, 3443, 3323, 3438, 3325, 3326, 3492, 3439, 3447, 3327,
     3493, 3494, 3449, 3450, 3597, 3452, 3504, 3451, 3620, 3453, 3454, 3506,
     3500, 3508, 3455, 3507, 3501, 3502, 3510, 3542]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 544,
    maskSum lsU (getMask i) = i + 169 := by decide

theorem M_ok : ∀ i ∈ Finset.range 544,
    maskSum lsU (getMask i) = i + 169 := by
  intro i hi
  have hi' : i < 544 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 169 ≤ n → n ≤ 712 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 169), ?_⟩
  have h := M_ok (n - 169) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 169 ≤ n → n + 169 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 169 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 169 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (169 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571724
