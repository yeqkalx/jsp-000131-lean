import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `452` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·168 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111320

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 168

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (3, 5), (20, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (13, 3), (3, 8), (9, 4),
   (20, 3), (11, 4), (3, 9), (13, 4), (3, 10),
   (9, 5), (20, 4), (11, 5), (3, 11), (13, 5),
   (3, 12), (9, 6), (3, 13), (11, 6), (20, 5),
   (3, 14), (9, 7), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 619 + 168 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     569, 583, 254, 386, 566, 255, 387, 400, 393, 571, 401, 598,
     390, 602, 394, 391, 402, 395, 408, 403, 618, 409, 606, 398,
     449, 406, 399, 410, 407, 622, 411, 630, 422, 451, 426, 423,
     414, 427, 440, 415, 1091, 441, 455, 430, 459, 438, 431, 442,
     439, 1095, 443, 1099, 470, 463, 474, 471, 446, 475, 664, 447,
     1103, 490, 487, 478]
  , [     491, 504, 479, 666, 505, 1127, 494, 1131, 502, 495, 506, 503,
     670, 507, 696, 671, 1135, 697, 711, 510, 715, 694, 511, 698,
     695, 2057, 699, 1154, 726, 719, 730, 727, 702, 731, 1169, 703,
     1158, 746, 743, 734, 747, 760, 735, 1171, 761, 1177, 750, 1166,
     758, 751, 762, 759, 1175, 763, 897, 2104, 1190, 1219, 1194, 766,
     898, 1195, 767, 899]
  , [     912, 905, 1223, 913, 1227, 902, 1199, 906, 903, 914, 907, 920,
     915, 1231, 921, 1239, 910, 961, 918, 911, 922, 919, 1255, 923,
     1259, 934, 963, 938, 935, 926, 939, 952, 927, 1263, 953, 967,
     942, 971, 950, 943, 954, 951, 1607, 955, 1410, 982, 975, 986,
     983, 958, 987, 1425, 959, 1414, 1002, 999, 990, 1003, 1016, 991,
     1427, 1017, 1433, 1006]
  , [     1422, 1014, 1007, 1018, 1015, 1431, 1019, 1435, 1654, 1446, 1475, 1450,
     1022, 1438, 1451, 1023, 1439, 2234, 1465, 1479, 1454, 1483, 1462, 1455,
     1466, 1463, 2238, 1467, 2584, 1494, 1487, 1498, 1495, 1470, 1499, 1688,
     1471, 2586, 1514, 1511, 1502, 1515, 1528, 1503, 1690, 1529, 2590, 1518,
     2433, 1526, 1519, 1530, 1527, 1694, 1531, 1720, 1695, 2435, 1721, 1735,
     1534, 1739, 1718, 1535]
  , [     1722, 1719, 2439, 1723, 2443, 1750, 1743, 1754, 1751, 1726, 1755, 2497,
     1727, 2447, 1770, 1767, 1758, 1771, 1784, 1759, 2499, 1785, 2471, 1774,
     2475, 1782, 1775, 1786, 1783, 2503, 1787, 1921, 2486, 2479, 2490, 2487,
     1790, 1922, 3147, 1791, 1923, 1936, 1929, 2494, 1937, 2712, 1926, 3151,
     1930, 1927, 1938, 1931, 1944, 1939, 2714, 1945, 3175, 1934, 1985, 1942,
     1935, 1946, 1943, 2718]
  , [     1947, 2744, 1958, 1987, 1962, 1959, 1950, 1963, 1976, 1951, 2746, 1977,
     1991, 1966, 1995, 1974, 1967, 1978, 1975, 2750, 1979, 3217, 2006, 1999,
     2010, 2007, 1982, 2011, 2808, 1983, 3219, 2026, 2023, 2014, 2027, 2040,
     2015, 2810, 2041, 3223, 2030, 2945, 2038, 2031, 2042, 2039, 2814, 2043,
     3243, 2815, 2947, 2960, 2953, 2046, 2961, 3275, 2047, 3247, 2954, 2951,
     2962, 2955, 2968, 2963]
  , [     3279, 2969, 3287, 2958, 3009, 2966, 2959, 2970, 2967, 3303, 2971, 3307,
     2982, 3011, 2986, 2983, 2974, 2987, 3000, 2975, 3311, 3001, 3015, 2990,
     3019, 2998, 2991, 3002, 2999, 3655, 3003, 3458, 3030, 3023, 3034, 3031,
     3006, 3035, 3473, 3007, 3462, 3050, 3047, 3038, 3051, 3064, 3039, 3475,
     3065, 3481, 3054, 3470, 3062, 3055, 3066, 3063, 3479, 3067, 3483, 3702,
     3494, 3523, 3498, 3070]
  , [     3486, 3499, 3071, 3487]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 452,
    maskSum lsU (getMask i) = i + 168 := by decide

theorem M_ok : ∀ i ∈ Finset.range 452,
    maskSum lsU (getMask i) = i + 168 := by
  intro i hi
  have hi' : i < 452 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 168 ≤ n → n ≤ 619 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 168), ?_⟩
  have h := M_ok (n - 168) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 168 ≤ n → n + 168 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 168 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 168 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (168 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111320
