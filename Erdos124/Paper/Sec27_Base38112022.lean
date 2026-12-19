import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 20, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 20, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `438` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·86 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38112022

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 20, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 86

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (20, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (20, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (20, 2), (22, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (8, 4), (3, 8), (20, 3),
   (22, 3), (11, 4), (3, 9), (8, 5), (3, 10),
   (20, 4), (11, 5), (3, 11), (22, 4), (8, 6),
   (3, 12), (3, 13), (11, 6), (8, 7), (20, 5),
   (3, 14), (22, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 523 + 86 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     118, 141, 122, 119, 260, 123, 125, 148, 162, 143, 149, 126,
     153, 194, 127, 150, 195, 154, 151, 170, 155, 157, 171, 173,
     202, 199, 158, 203, 174, 159, 225, 175, 181, 206, 185, 226,
     207, 182, 227, 186, 183, 233, 187, 189, 218, 215, 234, 219,
     190, 235, 237, 191, 354, 222, 310, 238, 223, 311, 239, 245,
     317, 249, 343, 362]
  , [     246, 318, 250, 247, 319, 251, 253, 389, 366, 351, 538, 254,
     373, 539, 255, 391, 557, 374, 397, 378, 375, 558, 379, 381,
     404, 418, 399, 405, 382, 409, 450, 383, 406, 451, 410, 407,
     426, 411, 413, 427, 429, 458, 455, 414, 459, 430, 415, 481,
     431, 437, 462, 441, 482, 463, 438, 483, 442, 439, 489, 443,
     445, 474, 471, 490]
  , [     475, 446, 491, 493, 447, 665, 478, 639, 494, 479, 666, 495,
     501, 667, 505, 683, 685, 502, 711, 506, 503, 686, 507, 509,
     687, 693, 718, 697, 510, 719, 694, 511, 698, 695, 745, 699,
     701, 730, 727, 746, 731, 702, 747, 749, 703, 866, 734, 822,
     750, 735, 823, 751, 757, 829, 761, 855, 874, 758, 830, 762,
     759, 831, 763, 765]
  , [     901, 878, 863, 1091, 766, 885, 1066, 767, 903, 1067, 886, 909,
     890, 887, 1099, 891, 893, 916, 930, 911, 917, 894, 921, 962,
     895, 918, 963, 922, 919, 938, 923, 925, 939, 941, 970, 967,
     926, 971, 942, 927, 993, 943, 949, 974, 953, 994, 975, 950,
     995, 954, 951, 1001, 955, 957, 986, 983, 1002, 987, 958, 1003,
     1005, 959, 1150, 990]
  , [     1218, 1006, 991, 1219, 1007, 1013, 1194, 1017, 1181, 1195, 1014, 1226,
     1018, 1015, 1227, 1019, 1021, 1249, 1199, 1205, 1230, 1022, 1250, 1231,
     1023, 1251, 1210, 1207, 1257, 1211, 1213, 1242, 1239, 1258, 1243, 1214,
     1259, 1261, 1215, 1378, 1246, 1334, 1262, 1247, 1335, 1263, 1269, 1341,
     1273, 1367, 1386, 1270, 1342, 1274, 1271, 1343, 1275, 1277, 1413, 1390,
     1375, 1562, 1278, 1397]
  , [     1563, 1279, 1415, 1581, 1398, 1421, 1402, 1399, 1582, 1403, 1405, 1428,
     1442, 1423, 1429, 1406, 1433, 1474, 1407, 1430, 1475, 1434, 1431, 1450,
     1435, 1437, 1451, 1453, 1482, 1479, 1438, 1483, 1454, 1439, 1505, 1455,
     1461, 1486, 1465, 1506, 1487, 1462, 1507, 1466, 1463, 1513, 1467, 1469,
     1498, 1495, 1514, 1499, 1470, 1515, 1517, 1471, 1689, 1502, 1663, 1518,
     1503, 1690, 1519, 1525]
  , [     1691, 1529, 1707, 1709, 1526, 1735, 1530, 1527, 1710, 1531, 1533, 1711,
     1717, 1742, 1721, 1534, 1743, 1718, 1535, 1722, 1719, 1769, 1723, 1725,
     1754, 1751, 1770, 1755, 1726, 1771, 1773, 1727, 1890, 1758, 1846, 1774,
     1759, 1847, 1775, 1781, 1853, 1785, 1879, 1898, 1782, 1854, 1786, 1783,
     1855, 1787, 1789, 1925, 1902, 1887]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 438,
    maskSum lsU (getMask i) = i + 86 := by decide

theorem M_ok : ∀ i ∈ Finset.range 438,
    maskSum lsU (getMask i) = i + 86 := by
  intro i hi
  have hi' : i < 438 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 86 ≤ n → n ≤ 523 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 86), ?_⟩
  have h := M_ok (n - 86) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 86 ≤ n → n + 86 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 86 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 86 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (86 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38112022
