import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `396` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·100 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35721

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 100

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (21, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (21, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (3, 5), (7, 3), (21, 2), (5, 4), (3, 6),
   (3, 7), (7, 4), (5, 5), (3, 8), (21, 3),
   (5, 6), (7, 5), (3, 9), (3, 10), (5, 7),
   (7, 6), (3, 11), (21, 4), (5, 8), (3, 12),
   (7, 7), (3, 13), (5, 9), (21, 5), (3, 14),
   (7, 8), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 100 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     178, 224, 180, 179, 184, 181, 216, 182, 228, 186, 183, 188,
     187, 220, 189, 234, 190, 236, 222, 191, 237, 223, 238, 286,
     332, 239, 287, 242, 513, 244, 243, 248, 245, 352, 246, 307,
     250, 247, 252, 251, 356, 253, 311, 254, 315, 348, 255, 362,
     318, 364, 350, 319, 365, 351, 366, 416, 402, 367, 404, 370,
     408, 372, 371, 376]
  , [     373, 410, 374, 412, 378, 375, 380, 379, 414, 381, 429, 382,
     430, 608, 383, 431, 568, 434, 480, 436, 435, 440, 437, 472,
     438, 484, 442, 439, 444, 443, 476, 445, 490, 446, 492, 478,
     447, 493, 479, 494, 664, 628, 495, 632, 498, 666, 500, 499,
     504, 501, 636, 502, 670, 506, 503, 508, 507, 775, 509, 687,
     510, 690, 736, 511]
  , [     691, 696, 693, 728, 694, 740, 698, 695, 700, 699, 732, 701,
     746, 702, 748, 734, 703, 749, 735, 750, 798, 844, 751, 799,
     754, 1029, 756, 755, 760, 757, 864, 758, 819, 762, 759, 764,
     763, 868, 765, 823, 766, 827, 860, 767, 874, 830, 876, 862,
     831, 877, 863, 878, 928, 914, 879, 916, 882, 920, 884, 883,
     888, 885, 922, 886]
  , [     924, 890, 887, 892, 891, 926, 893, 941, 894, 942, 1124, 895,
     943, 1084, 946, 992, 948, 947, 952, 949, 984, 950, 996, 954,
     951, 956, 955, 988, 957, 1002, 958, 1004, 990, 959, 1005, 991,
     1006, 1180, 1146, 1007, 1148, 1010, 1182, 1012, 1011, 1016, 1013, 1287,
     1014, 1199, 1018, 1015, 1020, 1019, 1203, 1021, 1205, 1022, 1206, 1252,
     1023, 1207, 1212, 1211]
  , [     1244, 1213, 1258, 1214, 1260, 1246, 1215, 1261, 1247, 1262, 1310, 1356,
     1263, 1311, 1266, 1537, 1268, 1267, 1272, 1269, 1376, 1270, 1331, 1274,
     1271, 1276, 1275, 1380, 1277, 1335, 1278, 1339, 1372, 1279, 1386, 1342,
     1388, 1374, 1343, 1389, 1375, 1390, 1440, 1426, 1391, 1428, 1394, 1432,
     1396, 1395, 1400, 1397, 1434, 1398, 1436, 1402, 1399, 1404, 1403, 1438,
     1405, 1453, 1406, 1454]
  , [     1632, 1407, 1455, 1592, 1458, 1504, 1460, 1459, 1464, 1461, 1496, 1462,
     1508, 1466, 1463, 1468, 1467, 1500, 1469, 1514, 1470, 1516, 1502, 1471,
     1517, 1503, 1518, 1688, 1652, 1519, 1656, 1522, 1690, 1524, 1523, 1528,
     1525, 1660, 1526, 1694, 1530, 1527, 1532, 1531, 1799, 1533, 1711, 1534,
     1714, 1760, 1535, 1715, 1720, 1717, 1752, 1718, 1764, 1722, 1719, 1724,
     1723, 1756, 1725, 1770]
  , [     1726, 1772, 1758, 1727, 1773, 1759, 1774, 1822, 1868, 1775, 1823, 1778]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 396,
    maskSum lsU (getMask i) = i + 100 := by decide

theorem M_ok : ∀ i ∈ Finset.range 396,
    maskSum lsU (getMask i) = i + 100 := by
  intro i hi
  have hi' : i < 396 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 100 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 100), ?_⟩
  have h := M_ok (n - 100) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 100 ≤ n → n + 100 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 100 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 100 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (100 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35721
