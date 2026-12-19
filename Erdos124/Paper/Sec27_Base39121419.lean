import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 12, 14, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 12, 14, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `499` entries for the `12` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·170 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39121419

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 12, 14, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 170

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (12, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (12, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (12, 1), (14, 1),
   (19, 1), (3, 3), (3, 4), (9, 2), (12, 2),
   (14, 2), (3, 5), (19, 2), (3, 6), (9, 3),
   (12, 3), (3, 7), (14, 3), (3, 8), (9, 4),
   (19, 3), (3, 9), (12, 4), (14, 4), (3, 10),
   (9, 5), (19, 4), (3, 11), (12, 5), (3, 12),
   (9, 6), (14, 5), (3, 13), (19, 5), (12, 6),
   (3, 14), (9, 7), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 668 + 170 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     531, 254, 546, 537, 255, 547, 400, 393, 553, 401, 390, 416,
     539, 391, 417, 402, 395, 555, 403, 448, 418, 409, 398, 419,
     406, 399, 425, 407, 433, 422, 411, 451, 423, 464, 434, 427,
     414, 435, 480, 415, 441, 430, 466, 438, 431, 467, 439, 482,
     473, 443, 483, 470, 463, 489, 471, 446, 486, 475, 447, 487,
     1065, 498, 491, 478]
  , [     499, 1091, 479, 505, 494, 656, 502, 495, 657, 503, 672, 1070,
     507, 673, 658, 651, 1079, 659, 510, 674, 665, 511, 675, 662,
     655, 681, 663, 689, 678, 667, 707, 679, 720, 690, 683, 670,
     691, 736, 671, 697, 686, 722, 694, 687, 723, 695, 738, 729,
     699, 739, 726, 719, 745, 727, 702, 742, 731, 703, 743, 2130,
     754, 747, 734, 755]
  , [     1159, 735, 761, 750, 2134, 758, 751, 1186, 759, 1166, 1187, 763,
     1167, 1193, 1175, 1201, 1190, 766, 1219, 1191, 767, 1202, 912, 905,
     1203, 913, 902, 928, 1198, 903, 929, 914, 907, 1207, 915, 960,
     930, 921, 910, 931, 918, 911, 937, 919, 945, 934, 923, 963,
     935, 976, 946, 939, 926, 947, 992, 927, 953, 942, 978, 950,
     943, 979, 951, 994]
  , [     985, 955, 995, 982, 975, 1001, 983, 958, 998, 987, 959, 999,
     1577, 1010, 1003, 990, 1011, 1415, 991, 1017, 1006, 1579, 1014, 1007,
     1442, 1015, 1422, 1443, 1019, 1423, 1449, 1431, 1457, 1446, 1022, 1475,
     1447, 1023, 1458, 1451, 1438, 1459, 1504, 1439, 1465, 1454, 1490, 1462,
     1455, 1491, 1463, 1506, 1497, 1467, 1507, 1494, 1487, 1513, 1495, 1470,
     1510, 1499, 1471, 1511]
  , [     2439, 1522, 1515, 1502, 1523, 2451, 1503, 1529, 1518, 1680, 1526, 1519,
     1681, 1527, 1696, 2481, 1531, 1697, 1682, 1675, 2512, 1683, 1534, 1698,
     1689, 1535, 1699, 1686, 1679, 1705, 1687, 1713, 1702, 1691, 1731, 1703,
     1744, 1714, 1707, 1694, 1715, 1760, 1695, 1721, 1710, 1746, 1718, 1711,
     1747, 1719, 1762, 1753, 1723, 1763, 1750, 1743, 1769, 1751, 1726, 1766,
     1755, 1727, 1767, 2555]
  , [     1778, 1771, 1758, 1779, 2707, 1759, 1785, 1774, 2559, 1782, 1775, 2703,
     1783, 2711, 2737, 1787, 2715, 2755, 2727, 2768, 2738, 1790, 2718, 2739,
     1791, 2719, 1936, 1929, 2770, 1937, 1926, 1952, 2743, 1927, 1953, 1938,
     1931, 2774, 1939, 1984, 1954, 1945, 1934, 1955, 1942, 1935, 1961, 1943,
     1969, 1958, 1947, 1987, 1959, 2000, 1970, 1963, 1950, 1971, 2016, 1951,
     1977, 1966, 2002, 1974]
  , [     1967, 2003, 1975, 2018, 2009, 1979, 2019, 2006, 1999, 2025, 2007, 1982,
     2022, 2011, 1983, 2023, 2951, 2034, 2027, 2014, 2035, 2963, 2015, 2041,
     2030, 2958, 2038, 2031, 2959, 2039, 2967, 2993, 2043, 2971, 3011, 2983,
     3024, 2994, 2046, 2974, 2995, 2047, 2975, 3001, 2990, 3026, 2998, 2991,
     3027, 2999, 3042, 3033, 3003, 3043, 3030, 3023, 3049, 3031, 3006, 3046,
     3035, 3007, 3047, 3625]
  , [     3058, 3051, 3038, 3059, 3463, 3039, 3065, 3054, 3627, 3062, 3055, 3490,
     3063, 3470, 3491, 3067, 3471, 3497, 3479, 3505, 3494, 3070, 3523, 3495,
     3071, 3506, 3499, 3486, 3507, 3552, 3487, 3513, 3502, 3538, 3510, 3503,
     3539, 3511, 3554, 3545, 3515, 3555, 3542, 3535, 3561, 3543, 3518, 3558,
     3547, 3519, 3559]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 499,
    maskSum lsU (getMask i) = i + 170 := by decide

theorem M_ok : ∀ i ∈ Finset.range 499,
    maskSum lsU (getMask i) = i + 170 := by
  intro i hi
  have hi' : i < 499 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 170 ≤ n → n ≤ 668 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 170), ?_⟩
  have h := M_ok (n - 170) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 170 ≤ n → n + 170 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 170 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 170 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (170 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39121419
