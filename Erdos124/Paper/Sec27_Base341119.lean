import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 11, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 11, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `453` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·73 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341119

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 11, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 73

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (11, 2),
   (3, 5), (4, 4), (19, 2), (3, 6), (4, 5),
   (11, 3), (3, 7), (4, 6), (3, 8), (19, 3),
   (11, 4), (4, 7), (3, 9), (3, 10), (4, 8),
   (19, 4), (11, 5), (3, 11), (4, 9), (3, 12),
   (4, 10), (3, 13), (11, 6), (19, 5), (4, 11),
   (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 525 + 73 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     111, 117, 118, 121, 122, 119, 138, 123, 256, 124, 145, 140,
     125, 126, 141, 142, 127, 163, 143, 149, 150, 153, 154, 151,
     169, 155, 167, 156, 171, 177, 157, 158, 201, 173, 159, 180,
     203, 175, 181, 182, 185, 186, 183, 212, 187, 207, 188, 214,
     217, 189, 190, 233, 219, 191, 220, 235, 241, 221, 222, 311,
     237, 223, 244, 316]
  , [     239, 245, 246, 249, 250, 247, 319, 251, 363, 252, 349, 350,
     253, 254, 351, 372, 255, 367, 373, 374, 377, 378, 375, 394,
     379, 585, 380, 401, 396, 381, 382, 397, 398, 383, 419, 399,
     405, 406, 409, 410, 407, 425, 411, 423, 412, 427, 433, 413,
     414, 457, 429, 415, 436, 459, 431, 437, 438, 441, 442, 439,
     468, 443, 463, 444]
  , [     470, 473, 445, 446, 489, 475, 447, 476, 491, 497, 477, 478,
     661, 493, 479, 500, 663, 495, 501, 502, 505, 506, 503, 669,
     507, 713, 508, 671, 692, 509, 510, 693, 694, 511, 698, 695,
     724, 699, 719, 700, 726, 729, 701, 702, 745, 731, 703, 732,
     747, 753, 733, 734, 823, 749, 735, 756, 828, 751, 757, 758,
     761, 762, 759, 831]
  , [     763, 875, 764, 861, 862, 765, 766, 863, 884, 767, 879, 885,
     886, 889, 890, 887, 906, 891, 1054, 892, 913, 908, 893, 894,
     909, 910, 895, 931, 911, 917, 918, 921, 922, 919, 937, 923,
     935, 924, 939, 945, 925, 926, 969, 941, 927, 948, 971, 943,
     949, 950, 953, 954, 951, 980, 955, 975, 956, 982, 985, 957,
     958, 1001, 987, 959]
  , [     988, 1003, 1009, 989, 990, 1167, 1005, 991, 1012, 1178, 1007, 1013,
     1014, 1017, 1018, 1015, 1201, 1019, 1182, 1020, 1197, 1183, 1021, 1022,
     1199, 1205, 1023, 1209, 1210, 1207, 1236, 1211, 1231, 1212, 1238, 1241,
     1213, 1214, 1257, 1243, 1215, 1244, 1259, 1265, 1245, 1246, 1335, 1261,
     1247, 1268, 1340, 1263, 1269, 1270, 1273, 1274, 1271, 1343, 1275, 1387,
     1276, 1373, 1374, 1277]
  , [     1278, 1375, 1396, 1279, 1391, 1397, 1398, 1401, 1402, 1399, 1418, 1403,
     1609, 1404, 1425, 1420, 1405, 1406, 1421, 1422, 1407, 1443, 1423, 1429,
     1430, 1433, 1434, 1431, 1449, 1435, 1447, 1436, 1451, 1457, 1437, 1438,
     1481, 1453, 1439, 1460, 1483, 1455, 1461, 1462, 1465, 1466, 1463, 1492,
     1467, 1487, 1468, 1494, 1497, 1469, 1470, 1513, 1499, 1471, 1500, 1515,
     1521, 1501, 1502, 1685]
  , [     1517, 1503, 1524, 1687, 1519, 1525, 1526, 1529, 1530, 1527, 1693, 1531,
     1737, 1532, 1695, 1716, 1533, 1534, 1717, 1718, 1535, 1722, 1719, 1748,
     1723, 1743, 1724, 1750, 1753, 1725, 1726, 1769, 1755, 1727, 1756, 1771,
     1777, 1757, 1758, 1847, 1773, 1759, 1780, 1852, 1775, 1781, 1782, 1785,
     1786, 1783, 1855, 1787, 1899, 1788, 1885, 1886, 1789, 1790, 1887, 1908,
     1791, 1903, 1909, 1910]
  , [     1913, 1914, 1911, 1930, 1915]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 453,
    maskSum lsU (getMask i) = i + 73 := by decide

theorem M_ok : ∀ i ∈ Finset.range 453,
    maskSum lsU (getMask i) = i + 73 := by
  intro i hi
  have hi' : i < 453 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 73 ≤ n → n ≤ 525 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 73), ?_⟩
  have h := M_ok (n - 73) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 73 ≤ n → n + 73 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 73 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 73 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (73 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341119
