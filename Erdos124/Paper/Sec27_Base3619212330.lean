import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 19, 21, 23, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 19, 21, 23, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `430` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·21 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3619212330

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 19, 21, 23, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 21

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (21, 1),
   (23, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (19, 1), (21, 1),
   (23, 1), (3, 3), (30, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (19, 2), (21, 2), (23, 2),
   (3, 6), (30, 2), (6, 4), (3, 7), (3, 8),
   (19, 3), (6, 5), (21, 3), (23, 3), (3, 9),
   (30, 3), (6, 6), (3, 10), (19, 4), (3, 11),
   (21, 4), (23, 4), (6, 7), (3, 12), (30, 4),
   (3, 13), (6, 8), (19, 5), (21, 5), (3, 14),
   (23, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 450 + 21 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     16, 9, 32, 17, 10, 33, 18, 11, 34, 19, 13, 35,
     21, 14, 37, 22, 15, 38, 23, 24, 39, 40, 25, 48,
     41, 26, 49, 42, 27, 50, 43, 29, 51, 45, 30, 53,
     46, 31, 54, 47, 78, 55, 56, 79, 102, 57, 88, 103,
     58, 89, 112, 59, 90, 113, 61, 91, 114, 62, 93, 115,
     63, 94, 117, 110]
  , [     95, 118, 111, 159, 119, 120, 206, 183, 121, 207, 230, 122,
     216, 231, 123, 217, 240, 125, 218, 241, 126, 219, 242, 127,
     221, 243, 191, 222, 245, 238, 223, 246, 239, 350, 247, 248,
     351, 374, 249, 415, 375, 250, 462, 439, 251, 463, 486, 253,
     472, 487, 254, 473, 496, 255, 474, 497, 382, 475, 498, 383,
     477, 499, 447, 478]
  , [     501, 494, 479, 502, 495, 602, 503, 504, 603, 626, 505, 605,
     627, 506, 606, 629, 507, 607, 630, 509, 671, 631, 510, 718,
     695, 511, 719, 742, 634, 728, 743, 635, 729, 752, 637, 730,
     753, 638, 731, 754, 639, 733, 755, 703, 734, 757, 750, 735,
     758, 751, 862, 759, 760, 863, 886, 761, 927, 887, 762, 974,
     951, 763, 975, 998]
  , [     765, 984, 999, 766, 985, 1008, 767, 986, 1009, 894, 987, 1010,
     895, 989, 1011, 959, 990, 1013, 1006, 991, 1014, 1007, 1032, 1015,
     1016, 1033, 1056, 1017, 1034, 1057, 1018, 1035, 1058, 1019, 1037, 1059,
     1021, 1038, 1061, 1022, 1039, 1062, 1023, 1048, 1063, 1064, 1049, 1072,
     1065, 1050, 1073, 1066, 1051, 1074, 1067, 1053, 1075, 1069, 1054, 1077,
     1070, 1055, 1078, 1071]
  , [     1102, 1079, 1080, 1103, 1126, 1081, 1112, 1127, 1082, 1113, 1136, 1083,
     1114, 1137, 1085, 1115, 1138, 1086, 1117, 1139, 1087, 1118, 1141, 1134,
     1119, 1142, 1135, 1183, 1143, 1144, 1230, 1207, 1145, 1231, 1254, 1146,
     1240, 1255, 1147, 1241, 1264, 1149, 1242, 1265, 1150, 1243, 1266, 1151,
     1245, 1267, 1215, 1246, 1269, 1262, 1247, 1270, 1263, 1374, 1271, 1272,
     1375, 1398, 1273, 1439]
  , [     1399, 1274, 1486, 1463, 1275, 1487, 1510, 1277, 1496, 1511, 1278, 1497,
     1520, 1279, 1498, 1521, 1406, 1499, 1522, 1407, 1501, 1523, 1471, 1502,
     1525, 1518, 1503, 1526, 1519, 1626, 1527, 1528, 1627, 1650, 1529, 1629,
     1651, 1530, 1630, 1653, 1531, 1631, 1654, 1533, 1695, 1655, 1534, 1742,
     1719, 1535, 1743, 1766, 1658, 1752, 1767, 1659, 1753, 1776, 1661, 1754,
     1777, 1662, 1755, 1778]
  , [     1663, 1757, 1779, 1727, 1758, 1781, 1774, 1759, 1782, 1775, 1886, 1783,
     1784, 1887, 1910, 1785, 1951, 1911, 1786, 1998, 1975, 1787, 1999, 2022,
     1789, 2008, 2023, 1790, 2009, 2032, 1791, 2010, 2033, 1918, 2011, 2034,
     1919, 2013, 2035, 1983, 2014, 2037, 2030, 2015, 2038, 2031]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 430,
    maskSum lsU (getMask i) = i + 21 := by decide

theorem M_ok : ∀ i ∈ Finset.range 430,
    maskSum lsU (getMask i) = i + 21 := by
  intro i hi
  have hi' : i < 430 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 21 ≤ n → n ≤ 450 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 21), ?_⟩
  have h := M_ok (n - 21) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 21 ≤ n → n + 21 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 21 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 21 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (21 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3619212330
