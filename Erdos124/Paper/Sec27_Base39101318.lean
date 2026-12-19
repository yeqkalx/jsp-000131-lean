import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 13, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 13, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `450` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·157 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101318

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 13, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 157

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (13, 1),
   (18, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (13, 1),
   (18, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (13, 2), (3, 5), (18, 2), (3, 6), (9, 3),
   (10, 3), (3, 7), (13, 3), (18, 3), (3, 8),
   (9, 4), (10, 4), (3, 9), (13, 4), (3, 10),
   (9, 5), (10, 5), (18, 4), (3, 11), (13, 5),
   (3, 12), (9, 6), (10, 6), (3, 13), (18, 5),
   (3, 14), (9, 7), (13, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 606 + 157 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     239, 250, 574, 247, 251, 384, 614, 618, 385, 615, 254, 606,
     1024, 255, 386, 392, 622, 387, 393, 623, 634, 401, 631, 390,
     394, 1033, 391, 395, 408, 638, 403, 409, 418, 398, 648, 419,
     399, 410, 1049, 407, 411, 422, 426, 650, 423, 427, 414, 664,
     435, 415, 454, 430, 654, 455, 431, 442, 666, 439, 443, 482,
     462, 682, 483, 463]
  , [     446, 670, 471, 447, 486, 490, 686, 487, 491, 478, 698, 499,
     479, 699, 494, 718, 1118, 495, 506, 702, 503, 507, 703, 742,
     746, 1146, 743, 510, 734, 1152, 511, 735, 1153, 750, 1150, 2057,
     751, 762, 1154, 759, 763, 896, 1161, 2055, 897, 1169, 766, 1158,
     1162, 767, 898, 904, 1176, 899, 905, 1177, 1186, 913, 1544, 902,
     906, 1178, 903, 907]
  , [     920, 1190, 915, 921, 930, 910, 1182, 931, 911, 922, 1222, 919,
     923, 934, 938, 1210, 935, 939, 926, 1250, 947, 927, 966, 942,
     1214, 967, 943, 954, 1254, 951, 955, 994, 974, 1246, 995, 975,
     958, 1595, 983, 959, 998, 1002, 1274, 999, 1003, 990, 1408, 1011,
     991, 1409, 1006, 1278, 1630, 1007, 1018, 1410, 1015, 1019, 1411, 1417,
     1647, 1658, 1425, 1022]
  , [     1414, 1418, 1023, 1415, 1419, 1432, 1662, 1427, 1433, 1442, 1422, 1672,
     1443, 1423, 1434, 2219, 1431, 1435, 1446, 1450, 1674, 1447, 1451, 1438,
     1688, 1459, 1439, 1478, 1454, 1678, 1479, 1455, 1466, 1690, 1463, 1467,
     1506, 1486, 1706, 1507, 1487, 1470, 1694, 1495, 1471, 1510, 1514, 1710,
     1511, 1515, 1502, 1722, 1523, 1503, 1723, 1518, 1742, 2662, 1519, 1530,
     1726, 1527, 1531, 1727]
  , [     1766, 1770, 2440, 1767, 1534, 1758, 2671, 1535, 1759, 2679, 1774, 2442,
     3081, 1775, 1786, 2456, 1783, 1787, 1920, 2466, 2446, 1921, 2467, 1790,
     2458, 3097, 1791, 1922, 1928, 2474, 1923, 1929, 2475, 2462, 1937, 2483,
     1926, 1930, 2478, 1927, 1931, 1944, 2490, 1939, 1945, 1954, 1934, 2510,
     1955, 1935, 1946, 2494, 1943, 1947, 1958, 1962, 2538, 1959, 1963, 1950,
     2526, 1971, 1951, 1990]
  , [     1966, 2542, 1991, 1967, 1978, 2554, 1975, 1979, 2018, 1998, 2790, 2019,
     1999, 1982, 2558, 2007, 1983, 2022, 2026, 3201, 2023, 2027, 2014, 2799,
     2035, 2015, 2807, 2030, 2944, 3209, 2031, 2042, 3217, 2039, 2043, 3210,
     2815, 2946, 2952, 3224, 2046, 2953, 3225, 2047, 2961, 3592, 2950, 2954,
     3226, 2951, 2955, 2968, 3238, 2963, 2969, 2978, 2958, 3230, 2979, 2959,
     2970, 3270, 2967, 2971]
  , [     2982, 2986, 3258, 2983, 2987, 2974, 3298, 2995, 2975, 3014, 2990, 3262,
     3015, 2991, 3002, 3302, 2999, 3003, 3042, 3022, 3294, 3043, 3023, 3006,
     3643, 3031, 3007, 3046, 3050, 3322, 3047, 3051, 3038, 3456, 3059, 3039,
     3457, 3054, 3326, 3678, 3055, 3066, 3458, 3063, 3067, 3459, 3465, 3695,
     3706, 3473, 3070, 3462, 3466, 3071, 3463, 3467, 3480, 3710, 3475, 3481,
     3490, 3470, 3720, 3491]
  , [     3471, 3482]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 450,
    maskSum lsU (getMask i) = i + 157 := by decide

theorem M_ok : ∀ i ∈ Finset.range 450,
    maskSum lsU (getMask i) = i + 157 := by
  intro i hi
  have hi' : i < 450 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 157 ≤ n → n ≤ 606 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 157), ?_⟩
  have h := M_ok (n - 157) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 157 ≤ n → n + 157 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 157 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 157 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (157 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101318
