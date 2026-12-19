import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `388` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·108 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35729

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 108

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (5, 2),
   (3, 3), (29, 1), (7, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (5, 2),
   (3, 3), (29, 1), (7, 2), (3, 4), (5, 3),
   (3, 5), (7, 3), (5, 4), (3, 6), (29, 2),
   (3, 7), (7, 4), (5, 5), (3, 8), (5, 6),
   (7, 5), (3, 9), (29, 3), (3, 10), (5, 7),
   (7, 6), (3, 11), (5, 8), (3, 12), (29, 4),
   (7, 7), (3, 13), (5, 9), (3, 14), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 108 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     180, 179, 184, 181, 216, 182, 232, 186, 183, 188, 187, 220,
     189, 236, 190, 283, 222, 191, 238, 223, 513, 239, 240, 334,
     303, 241, 335, 242, 305, 244, 243, 248, 245, 307, 246, 309,
     250, 247, 252, 251, 311, 253, 315, 254, 317, 364, 255, 400,
     350, 319, 366, 351, 402, 367, 368, 403, 408, 369, 424, 370,
     456, 372, 371, 376]
  , [     373, 428, 374, 460, 378, 375, 380, 379, 462, 381, 432, 382,
     464, 433, 383, 434, 600, 436, 435, 440, 437, 472, 438, 488,
     442, 439, 444, 443, 476, 445, 492, 446, 658, 478, 447, 494,
     479, 625, 495, 496, 712, 628, 497, 632, 498, 684, 500, 499,
     504, 501, 636, 502, 718, 506, 503, 508, 507, 689, 509, 690,
     510, 692, 691, 511]
  , [     693, 728, 694, 744, 698, 695, 700, 699, 732, 701, 748, 702,
     795, 734, 703, 750, 735, 1029, 751, 752, 846, 815, 753, 847,
     754, 817, 756, 755, 760, 757, 819, 758, 821, 762, 759, 764,
     763, 823, 765, 827, 766, 829, 876, 767, 912, 862, 831, 878,
     863, 914, 879, 880, 915, 920, 881, 936, 882, 968, 884, 883,
     888, 885, 940, 886]
  , [     972, 890, 887, 892, 891, 974, 893, 944, 894, 976, 945, 895,
     946, 1116, 948, 947, 952, 949, 984, 950, 1000, 954, 951, 956,
     955, 988, 957, 1004, 958, 1138, 990, 959, 1006, 991, 1141, 1007,
     1008, 1228, 1146, 1009, 1148, 1010, 1230, 1012, 1011, 1016, 1013, 1201,
     1014, 1202, 1018, 1015, 1020, 1019, 1205, 1021, 1206, 1022, 1210, 1207,
     1023, 1211, 1244, 1213]
  , [     1260, 1214, 1307, 1246, 1215, 1262, 1247, 1537, 1263, 1264, 1358, 1327,
     1265, 1359, 1266, 1329, 1268, 1267, 1272, 1269, 1331, 1270, 1333, 1274,
     1271, 1276, 1275, 1335, 1277, 1339, 1278, 1341, 1388, 1279, 1424, 1374,
     1343, 1390, 1375, 1426, 1391, 1392, 1427, 1432, 1393, 1448, 1394, 1480,
     1396, 1395, 1400, 1397, 1452, 1398, 1484, 1402, 1399, 1404, 1403, 1486,
     1405, 1456, 1406, 1488]
  , [     1457, 1407, 1458, 1624, 1460, 1459, 1464, 1461, 1496, 1462, 1512, 1466,
     1463, 1468, 1467, 1500, 1469, 1516, 1470, 1682, 1502, 1471, 1518, 1503,
     1649, 1519, 1520, 1736, 1652, 1521, 1656, 1522, 1708, 1524, 1523, 1528,
     1525, 1660, 1526, 1742, 1530, 1527, 1532, 1531, 1713, 1533, 1714, 1534,
     1716, 1715, 1535, 1717, 1752, 1718, 1768, 1722, 1719, 1724, 1723, 1756,
     1725, 1772, 1726, 1819]
  , [     1758, 1727, 1774, 1759]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 388,
    maskSum lsU (getMask i) = i + 108 := by decide

theorem M_ok : ∀ i ∈ Finset.range 388,
    maskSum lsU (getMask i) = i + 108 := by
  intro i hi
  have hi' : i < 388 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 108 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 108), ?_⟩
  have h := M_ok (n - 108) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 108 ≤ n → n + 108 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 108 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 108 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (108 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35729
