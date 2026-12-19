import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `430` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·89 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35817

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 89

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (17, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (17, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5), (17, 2), (8, 3), (5, 4), (3, 6),
   (3, 7), (5, 5), (8, 4), (17, 3), (3, 8),
   (5, 6), (3, 9), (8, 5), (3, 10), (5, 7),
   (17, 4), (3, 11), (8, 6), (5, 8), (3, 12),
   (17, 5), (3, 13), (5, 9), (8, 7), (3, 14),
   (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 518 + 89 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     125, 152, 126, 149, 153, 127, 154, 194, 151, 155, 195, 165,
     157, 166, 158, 198, 167, 159, 199, 203, 173, 281, 174, 282,
     206, 175, 184, 207, 181, 185, 182, 186, 214, 183, 187, 215,
     219, 189, 229, 190, 230, 222, 191, 231, 223, 309, 313, 237,
     314, 238, 311, 315, 239, 248, 317, 245, 249, 246, 250, 319,
     247, 251, 536, 576]
  , [     253, 392, 254, 389, 393, 255, 376, 579, 373, 377, 374, 378,
     397, 375, 379, 583, 587, 381, 408, 382, 405, 409, 383, 410,
     450, 407, 411, 451, 421, 413, 422, 414, 454, 423, 415, 455,
     459, 429, 606, 430, 615, 462, 431, 440, 463, 437, 441, 438,
     442, 470, 439, 443, 471, 475, 445, 485, 446, 486, 478, 447,
     487, 479, 664, 638]
  , [     493, 665, 494, 666, 706, 495, 504, 707, 501, 505, 502, 506,
     710, 503, 507, 711, 715, 509, 793, 510, 794, 718, 511, 696,
     719, 693, 697, 694, 698, 726, 695, 699, 727, 731, 701, 741,
     702, 742, 734, 703, 743, 735, 821, 825, 749, 826, 750, 823,
     827, 751, 760, 829, 757, 761, 758, 762, 831, 759, 763, 1047,
     1051, 765, 904, 766]
  , [     901, 905, 767, 888, 1055, 885, 889, 886, 890, 909, 887, 891,
     1071, 1080, 893, 920, 894, 917, 921, 895, 922, 962, 919, 923,
     963, 933, 925, 934, 926, 966, 935, 927, 967, 971, 941, 1160,
     942, 1157, 974, 943, 952, 975, 949, 953, 950, 954, 982, 951,
     955, 983, 987, 957, 997, 958, 998, 990, 959, 999, 991, 1175,
     1179, 1005, 1189, 1006]
  , [     1190, 1182, 1007, 1016, 1183, 1013, 1017, 1014, 1018, 1198, 1015, 1019,
     1199, 1208, 1021, 1205, 1022, 1206, 1210, 1023, 1207, 1211, 1239, 1243,
     1213, 1253, 1214, 1254, 1246, 1215, 1255, 1247, 1333, 1337, 1261, 1338,
     1262, 1335, 1339, 1263, 1272, 1341, 1269, 1273, 1270, 1274, 1343, 1271,
     1275, 1560, 1600, 1277, 1416, 1278, 1413, 1417, 1279, 1400, 1603, 1397,
     1401, 1398, 1402, 1421]
  , [     1399, 1403, 1607, 1611, 1405, 1432, 1406, 1429, 1433, 1407, 1434, 1474,
     1431, 1435, 1475, 1445, 1437, 1446, 1438, 1478, 1447, 1439, 1479, 1483,
     1453, 1630, 1454, 1639, 1486, 1455, 1464, 1487, 1461, 1465, 1462, 1466,
     1494, 1463, 1467, 1495, 1499, 1469, 1509, 1470, 1510, 1502, 1471, 1511,
     1503, 1688, 1662, 1517, 1689, 1518, 1690, 1730, 1519, 1528, 1731, 1525,
     1529, 1526, 1530, 1734]
  , [     1527, 1531, 1735, 1739, 1533, 1817, 1534, 1818, 1742, 1535, 1720, 1743,
     1717, 1721, 1718, 1722, 1750, 1719, 1723, 1751, 1755, 1725, 1765, 1726,
     1766, 1758, 1727, 1767, 1759, 1845, 1849, 1773, 1850, 1774, 1847, 1851,
     1775, 1784, 1853, 1781, 1785, 1782, 1786, 1855, 1783, 1787]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 430,
    maskSum lsU (getMask i) = i + 89 := by decide

theorem M_ok : ∀ i ∈ Finset.range 430,
    maskSum lsU (getMask i) = i + 89 := by
  intro i hi
  have hi' : i < 430 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 89 ≤ n → n ≤ 518 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 89), ?_⟩
  have h := M_ok (n - 89) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 89 ≤ n → n + 89 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 89 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 89 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (89 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35817
