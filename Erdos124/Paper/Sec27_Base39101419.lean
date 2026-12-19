import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 14, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 14, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·188 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101419

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 14, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 188

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (14, 2), (3, 5), (19, 2), (3, 6), (9, 3),
   (10, 3), (3, 7), (14, 3), (3, 8), (9, 4),
   (19, 3), (10, 4), (3, 9), (14, 4), (3, 10),
   (9, 5), (10, 5), (19, 4), (3, 11), (3, 12),
   (9, 6), (14, 5), (10, 6), (3, 13), (19, 5),
   (3, 14), (9, 7), (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 604 + 188 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     403, 409, 398, 424, 449, 399, 406, 410, 1024, 407, 411, 422,
     426, 451, 423, 427, 414, 440, 465, 415, 441, 430, 455, 459,
     431, 438, 442, 467, 439, 443, 488, 682, 463, 470, 474, 446,
     471, 475, 447, 490, 686, 487, 491, 478, 504, 698, 479, 505,
     494, 744, 1054, 495, 502, 506, 702, 503, 507, 703, 746, 1078,
     743, 747, 510, 760]
  , [     1128, 511, 761, 750, 1114, 1086, 751, 758, 762, 1130, 759, 763,
     1131, 897, 1144, 2072, 1119, 766, 1134, 898, 767, 1135, 899, 905,
     912, 1143, 1147, 913, 902, 906, 2115, 903, 907, 914, 920, 1151,
     915, 921, 910, 936, 961, 911, 918, 922, 1162, 919, 923, 934,
     938, 963, 935, 939, 926, 952, 977, 927, 953, 942, 967, 971,
     943, 950, 954, 979]
  , [     951, 955, 1000, 1182, 975, 982, 986, 958, 983, 987, 959, 1002,
     1206, 999, 1003, 990, 1016, 1256, 991, 1017, 1006, 1242, 1214, 1007,
     1014, 1018, 1258, 1015, 1019, 1259, 1246, 1272, 1594, 1247, 1022, 1262,
     1640, 1023, 1263, 1270, 1274, 1598, 1271, 1275, 1599, 1409, 2218, 1639,
     1643, 1278, 1656, 1410, 1279, 1657, 1411, 1417, 1424, 1647, 1654, 1425,
     1414, 1418, 1659, 1415]
  , [     1419, 1426, 1432, 2262, 1427, 1433, 1422, 1448, 1473, 1423, 1430, 1434,
     2283, 1431, 1435, 1446, 1450, 1475, 1447, 1451, 1438, 1464, 1489, 1439,
     1465, 1454, 1479, 1483, 1455, 1462, 1466, 1491, 1463, 1467, 1512, 1706,
     1487, 1494, 1498, 1470, 1495, 1499, 1471, 1514, 1710, 1511, 1515, 1502,
     1528, 1722, 1503, 1529, 1518, 1768, 2472, 1519, 1526, 1530, 1726, 1527,
     1531, 1727, 1770, 2474]
  , [     1767, 1771, 1534, 1784, 2488, 1535, 1785, 1774, 2478, 2503, 1775, 1782,
     1786, 2490, 1783, 1787, 2491, 1921, 2730, 2511, 2518, 1790, 2494, 1922,
     1791, 2495, 1923, 1929, 1936, 2539, 2526, 1937, 1926, 1930, 2553, 1927,
     1931, 1938, 1944, 2550, 1939, 1945, 1934, 1960, 1985, 1935, 1942, 1946,
     2795, 1943, 1947, 1958, 1962, 1987, 1959, 1963, 1950, 1976, 2001, 1951,
     1977, 1966, 1991, 1995]
  , [     1967, 1974, 1978, 2003, 1975, 1979, 2024, 2815, 1999, 2006, 2010, 1982,
     2007, 2011, 1983, 2026, 2954, 2023, 2027, 2014, 2040, 2968, 2015, 2041,
     2030, 2958, 2984, 2031, 2038, 2042, 2970, 2039, 2043, 2971, 2982, 2986,
     3011, 2983, 2046, 2974, 3000, 2047, 2975, 3001, 2990, 3015, 3019, 2991,
     2998, 3002, 3027, 2999, 3003, 3048, 3230, 3023, 3030, 3034, 3006, 3031,
     3035, 3007, 3050, 3254]
  , [     3047, 3051, 3038, 3064, 3304, 3039, 3065, 3054, 3290, 3262, 3055, 3062,
     3066, 3306, 3063, 3067, 3307, 3294, 3320, 3642, 3295, 3070, 3310, 3688,
     3071, 3311, 3318, 3322, 3646, 3319, 3323, 3647, 3457]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 188 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 188 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 188 ≤ n → n ≤ 604 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 188), ?_⟩
  have h := M_ok (n - 188) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 188 ≤ n → n + 188 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 188 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 188 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (188 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101419
