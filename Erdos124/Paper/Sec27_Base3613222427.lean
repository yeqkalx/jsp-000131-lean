import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 13, 22, 24, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 13, 22, 24, 27}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `248` entries for the `12` smallest labels of the row; the remaining
`36` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·193 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3613222427

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 13, 22, 24, 27}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 193

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (13, 1), (22, 1),
   (24, 1), (3, 3), (27, 1), (6, 2), (3, 4),
   (13, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (13, 1), (22, 1),
   (24, 1), (3, 3), (27, 1), (6, 2), (3, 4),
   (13, 2), (6, 3), (3, 5), (22, 2), (24, 2),
   (3, 6), (27, 2), (6, 4), (3, 7), (13, 3),
   (3, 8), (6, 5), (22, 3), (24, 3), (3, 9),
   (27, 3), (13, 4), (6, 6), (3, 10), (3, 11),
   (22, 4), (6, 7), (24, 4), (13, 5), (3, 12),
   (27, 4), (3, 13), (6, 8), (3, 14), (13, 6),
   (22, 5), (24, 5), (6, 9), (3, 15), (27, 5),
   (3, 16), (6, 10), (13, 7)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 440 + 193 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     757, 760, 992, 758, 761, 993, 759, 762, 994, 885, 763, 995,
     886, 765, 997, 887, 766, 998, 983, 767, 999, 1002, 893, 1053,
     1003, 894, 1054, 1005, 895, 1055, 1006, 991, 2051, 1007, 1077, 1080,
     1013, 1016, 1081, 1014, 1017, 1082, 1015, 1018, 1083, 1127, 1019, 1085,
     1223, 1021, 1086, 1318, 1022, 1087, 1248, 1023, 1119, 1249, 1135, 1309,
     1250, 1141, 1144, 1251]
  , [     1142, 1145, 1253, 1143, 1146, 1254, 1239, 1147, 1255, 1258, 1149, 1381,
     1259, 1150, 1382, 1261, 1151, 1383, 1262, 1247, 1479, 1263, 1342, 1570,
     1269, 1272, 1504, 1270, 1273, 1505, 1271, 1274, 1506, 1397, 1275, 1507,
     1398, 1277, 1509, 1399, 1278, 1510, 1495, 1279, 1511, 1514, 1405, 1633,
     1515, 1406, 1634, 1517, 1407, 1635, 1518, 1503, 1637, 1519, 1594, 1638,
     1525, 1528, 1639, 1526]
  , [     1529, 1735, 1527, 1530, 1830, 1645, 1531, 1760, 1646, 1533, 1761, 1647,
     1534, 1762, 1653, 1535, 1763, 1654, 1657, 1765, 1655, 1658, 1766, 1751,
     1659, 1767, 1770, 1661, 1893, 1771, 1662, 1894, 1773, 1663, 1895, 1774,
     1759, 1991, 1775, 1854, 2543, 1781, 1784, 2016, 1782, 1785, 2017, 1783,
     1786, 2018, 1909, 1787, 2019, 1910, 1789, 2021, 1911, 1790, 2022, 2007,
     1791, 2023, 2026, 1917]
  , [     2678, 2027, 1918, 2679, 2029, 1919, 2775, 2030, 2015, 2794, 2031, 2917,
     2795, 2037, 2040, 2797, 2038, 2041, 2798, 2039, 2042, 2799, 2878, 2043,
     2805, 2808, 2045, 2806, 2809, 2046, 2807, 2810, 2047, 2933, 2811, 3043,
     2934, 2813, 3045, 2935, 2814, 3046, 3031, 2815, 3047, 3050, 2941, 3101,
     3051, 2942, 3102, 3053, 2943, 3103, 3054, 3039]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 248,
    maskSum lsU (getMask i) = i + 193 := by decide

theorem M_ok : ∀ i ∈ Finset.range 248,
    maskSum lsU (getMask i) = i + 193 := by
  intro i hi
  have hi' : i < 248 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 193 ≤ n → n ≤ 440 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 193), ?_⟩
  have h := M_ok (n - 193) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 193 ≤ n → n + 193 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 193 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 193 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (193 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3613222427
