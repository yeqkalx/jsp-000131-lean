import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 16, 17, 23, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 16, 17, 23, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `413` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3616172328

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 16, 17, 23, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (16, 1), (17, 1),
   (23, 1), (3, 3), (28, 1), (6, 2), (3, 4),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (16, 1), (17, 1),
   (23, 1), (3, 3), (28, 1), (6, 2), (3, 4),
   (6, 3), (3, 5), (16, 2), (17, 2), (23, 2),
   (3, 6), (28, 2), (6, 4), (3, 7), (16, 3),
   (17, 3), (3, 8), (6, 5), (23, 3), (3, 9),
   (28, 3), (6, 6), (3, 10), (16, 4), (17, 4),
   (3, 11), (23, 4), (6, 7), (3, 12), (28, 4),
   (16, 5), (17, 5), (3, 13), (6, 8), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 437 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     11, 19, 64, 13, 21, 65, 14, 22, 24, 15, 23, 25,
     131, 38, 26, 48, 39, 27, 49, 80, 29, 50, 81, 30,
     51, 82, 31, 53, 83, 46, 54, 56, 47, 55, 57, 88,
     79, 58, 89, 153, 59, 90, 112, 61, 91, 113, 62, 93,
     114, 63, 94, 115, 179, 95, 117, 181, 110, 118, 120, 111,
     119, 121, 185, 216]
  , [     122, 186, 217, 123, 187, 218, 125, 189, 219, 126, 190, 221,
     127, 191, 222, 243, 347, 223, 245, 349, 238, 246, 248, 239,
     247, 249, 373, 437, 250, 374, 376, 251, 375, 377, 253, 472,
     378, 254, 473, 379, 255, 474, 381, 445, 475, 382, 446, 477,
     383, 447, 478, 499, 600, 479, 501, 601, 494, 502, 504, 495,
     503, 505, 625, 574]
  , [     506, 626, 575, 507, 627, 691, 509, 629, 693, 510, 630, 632,
     511, 631, 633, 697, 728, 634, 698, 729, 635, 699, 730, 637,
     701, 731, 638, 702, 733, 639, 703, 734, 755, 859, 735, 757,
     861, 750, 758, 760, 751, 759, 761, 885, 949, 762, 886, 888,
     763, 887, 889, 765, 984, 890, 766, 985, 891, 767, 986, 893,
     957, 987, 894, 958]
  , [     989, 895, 959, 990, 1011, 1026, 991, 1013, 1027, 1006, 1014, 1016,
     1007, 1015, 1017, 1032, 1040, 1018, 1033, 1041, 1019, 1034, 1042, 1021,
     1035, 1043, 1022, 1037, 1045, 1023, 1038, 1046, 1048, 1039, 1047, 1049,
     1155, 1062, 1050, 1072, 1063, 1051, 1073, 1104, 1053, 1074, 1105, 1054,
     1075, 1106, 1055, 1077, 1107, 1070, 1078, 1080, 1071, 1079, 1081, 1112,
     1103, 1082, 1113, 1177]
  , [     1083, 1114, 1136, 1085, 1115, 1137, 1086, 1117, 1138, 1087, 1118, 1139,
     1203, 1119, 1141, 1205, 1134, 1142, 1144, 1135, 1143, 1145, 1209, 1240,
     1146, 1210, 1241, 1147, 1211, 1242, 1149, 1213, 1243, 1150, 1214, 1245,
     1151, 1215, 1246, 1267, 1371, 1247, 1269, 1373, 1262, 1270, 1272, 1263,
     1271, 1273, 1397, 1461, 1274, 1398, 1400, 1275, 1399, 1401, 1277, 1496,
     1402, 1278, 1497, 1403]
  , [     1279, 1498, 1405, 1469, 1499, 1406, 1470, 1501, 1407, 1471, 1502, 1523,
     1624, 1503, 1525, 1625, 1518, 1526, 1528, 1519, 1527, 1529, 1649, 1598,
     1530, 1650, 1599, 1531, 1651, 1715, 1533, 1653, 1717, 1534, 1654, 1656,
     1535, 1655, 1657, 1721, 1752, 1658, 1722, 1753, 1659, 1723, 1754, 1661,
     1725, 1755, 1662, 1726, 1757, 1663, 1727, 1758, 1779, 1883, 1759, 1781,
     1885, 1774, 1782, 1784]
  , [     1775, 1783, 1785, 1909, 1973, 1786, 1910, 1912, 1787, 1911, 1913, 1789,
     2008, 1914, 1790, 2009, 1915, 1791, 2010, 1917, 1981, 2011, 1918, 1982,
     2013, 1919, 1983, 2014, 2035]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 413,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 413,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 413 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 437 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3616172328
