import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `523` entries for the `11` smallest labels of the row; the remaining
`23` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·197 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 197

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (22, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5),
   (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (22, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5),
   (7, 3), (22, 2), (3, 6), (11, 3), (3, 7),
   (7, 4), (3, 8), (22, 3), (11, 4), (7, 5),
   (3, 9), (3, 10), (7, 6), (11, 5), (3, 11),
   (22, 4), (3, 12), (7, 7), (3, 13), (11, 6),
   (3, 14), (22, 5), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 719 + 197 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     250, 247, 252, 251, 340, 253, 344, 341, 385, 254, 355, 342,
     255, 346, 343, 348, 347, 389, 349, 359, 364, 363, 350, 365,
     391, 351, 395, 366, 397, 370, 367, 372, 371, 376, 373, 399,
     377, 403, 374, 405, 378, 375, 380, 379, 421, 381, 407, 412,
     411, 382, 413, 423, 383, 427, 414, 429, 515, 415, 517, 430,
     521, 434, 431, 436]
  , [     435, 440, 437, 523, 441, 525, 438, 529, 442, 439, 444, 443,
     464, 445, 531, 465, 533, 446, 537, 466, 447, 468, 467, 472,
     469, 539, 473, 483, 470, 485, 474, 471, 476, 475, 543, 477,
     487, 492, 491, 478, 493, 563, 479, 565, 494, 569, 498, 495,
     500, 499, 504, 501, 571, 505, 573, 502, 593, 506, 503, 508,
     507, 575, 509, 595]
  , [     600, 597, 510, 601, 611, 511, 613, 602, 599, 604, 603, 645,
     605, 615, 620, 619, 606, 621, 647, 607, 651, 622, 653, 626,
     623, 628, 627, 632, 629, 655, 633, 659, 630, 661, 634, 631,
     636, 635, 677, 637, 663, 668, 667, 638, 669, 679, 639, 683,
     670, 685, 776, 671, 1045, 686, 1049, 690, 687, 692, 691, 696,
     693, 784, 697, 1053]
  , [     694, 1068, 698, 695, 700, 699, 720, 701, 792, 721, 1074, 702,
     803, 722, 703, 724, 723, 728, 725, 1078, 729, 739, 726, 741,
     730, 727, 732, 731, 1105, 733, 743, 748, 747, 734, 749, 824,
     735, 1109, 750, 1113, 754, 751, 756, 755, 760, 757, 848, 761,
     1117, 758, 1132, 762, 759, 764, 763, 852, 765, 856, 853, 897,
     766, 867, 854, 767]
  , [     858, 855, 860, 859, 901, 861, 871, 876, 875, 862, 877, 903,
     863, 907, 878, 909, 882, 879, 884, 883, 888, 885, 911, 889,
     915, 886, 917, 890, 887, 892, 891, 933, 893, 919, 924, 923,
     894, 925, 935, 895, 939, 926, 941, 1213, 927, 1233, 942, 1214,
     946, 943, 948, 947, 952, 949, 1237, 953, 1241, 950, 1238, 954,
     951, 956, 955, 976]
  , [     957, 1245, 977, 1260, 958, 1246, 978, 959, 980, 979, 984, 981,
     1266, 985, 995, 982, 997, 986, 983, 988, 987, 1270, 989, 999,
     1004, 1003, 990, 1005, 1277, 991, 1365, 1006, 1278, 1010, 1007, 1012,
     1011, 1016, 1013, 1371, 1017, 1373, 1014, 1388, 1018, 1015, 1020, 1019,
     1375, 1021, 1390, 1421, 1394, 1022, 1396, 1395, 1023, 1397, 1423, 1401,
     1427, 1398, 1429, 1402]
  , [     1399, 1404, 1403, 1445, 1405, 1431, 1436, 1435, 1406, 1437, 1447, 1407,
     1451, 1438, 1453, 1539, 1439, 1541, 1454, 1545, 1458, 1455, 1460, 1459,
     1464, 1461, 1547, 1465, 1549, 1462, 1553, 1466, 1463, 1468, 1467, 1488,
     1469, 1555, 1489, 1557, 1470, 1561, 1490, 1471, 1492, 1491, 1496, 1493,
     1563, 1497, 1507, 1494, 1509, 1498, 1495, 1500, 1499, 1567, 1501, 1511,
     1516, 1515, 1502, 1517]
  , [     1587, 1503, 1589, 1518, 1593, 1522, 1519, 1524, 1523, 1528, 1525, 1595,
     1529, 1597, 1526, 1617, 1530, 1527, 1532, 1531, 1599, 1533, 1619, 1624,
     1621, 1534, 1625, 1635, 1535, 1637, 1626, 1623, 1628, 1627, 1669, 1629,
     1639, 1644, 1643, 1630, 1645, 1671, 1631, 1675, 1646, 1677, 1650, 1647,
     1652, 1651, 1656, 1653, 1679, 1657, 1683, 1654, 1685, 1658, 1655, 1660,
     1659, 1701, 1661, 1687]
  , [     1692, 1691, 1662, 1693, 1703, 1663, 1707, 1694, 1709, 1800, 1695]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 523,
    maskSum lsU (getMask i) = i + 197 := by decide

theorem M_ok : ∀ i ∈ Finset.range 523,
    maskSum lsU (getMask i) = i + 197 := by
  intro i hi
  have hi' : i < 523 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 197 ≤ n → n ≤ 719 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 197), ?_⟩
  have h := M_ok (n - 197) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 197 ≤ n → n + 197 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 197 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 197 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (197 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base371122
