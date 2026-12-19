import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `468` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·71 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 71

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (19, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (19, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5), (19, 2), (8, 3), (5, 4), (3, 6),
   (3, 7), (5, 5), (8, 4), (3, 8), (19, 3),
   (5, 6), (3, 9), (8, 5), (3, 10), (5, 7),
   (19, 4), (3, 11), (8, 6), (5, 8), (3, 12),
   (3, 13), (5, 9), (8, 7), (19, 5), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 538 + 71 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     95, 109, 136, 110, 133, 114, 111, 138, 115, 120, 139, 117,
     121, 118, 122, 142, 119, 123, 143, 264, 125, 152, 126, 149,
     153, 127, 154, 168, 151, 155, 169, 166, 157, 198, 158, 171,
     199, 159, 173, 208, 174, 281, 178, 175, 210, 179, 184, 211,
     181, 185, 182, 186, 214, 183, 187, 215, 219, 189, 230, 190,
     303, 222, 191, 312]
  , [     223, 237, 313, 238, 314, 242, 239, 315, 243, 248, 317, 245,
     249, 246, 250, 319, 247, 251, 365, 392, 253, 389, 254, 367,
     394, 255, 376, 395, 373, 377, 374, 378, 398, 375, 379, 399,
     592, 381, 408, 382, 405, 409, 383, 410, 424, 407, 411, 425,
     422, 413, 454, 414, 427, 455, 415, 429, 464, 430, 606, 434,
     431, 466, 435, 440]
  , [     467, 437, 441, 438, 442, 470, 439, 443, 471, 475, 445, 486,
     446, 631, 478, 447, 776, 479, 493, 638, 494, 665, 498, 495,
     680, 499, 504, 681, 501, 505, 502, 506, 683, 503, 507, 685,
     720, 509, 793, 510, 687, 722, 511, 696, 723, 693, 697, 694,
     698, 726, 695, 699, 727, 731, 701, 742, 702, 815, 734, 703,
     824, 735, 749, 825]
  , [     750, 826, 754, 751, 827, 755, 760, 829, 757, 761, 758, 762,
     831, 759, 763, 877, 904, 765, 901, 766, 879, 906, 767, 888,
     907, 885, 889, 886, 890, 910, 887, 891, 911, 1080, 893, 920,
     894, 917, 921, 895, 922, 936, 919, 923, 937, 934, 925, 966,
     926, 939, 967, 927, 941, 976, 942, 1157, 946, 943, 978, 947,
     952, 979, 949, 953]
  , [     950, 954, 982, 951, 955, 983, 987, 957, 998, 958, 1173, 990,
     959, 1178, 991, 1005, 1179, 1006, 1190, 1010, 1007, 1182, 1011, 1016,
     1183, 1013, 1017, 1014, 1018, 1202, 1015, 1019, 1203, 1208, 1021, 1205,
     1022, 1206, 1210, 1023, 1207, 1211, 1239, 1243, 1213, 1254, 1214, 1327,
     1246, 1215, 1336, 1247, 1261, 1337, 1262, 1338, 1266, 1263, 1339, 1267,
     1272, 1341, 1269, 1273]
  , [     1270, 1274, 1343, 1271, 1275, 1389, 1416, 1277, 1413, 1278, 1391, 1418,
     1279, 1400, 1419, 1397, 1401, 1398, 1402, 1422, 1399, 1403, 1423, 1616,
     1405, 1432, 1406, 1429, 1433, 1407, 1434, 1448, 1431, 1435, 1449, 1446,
     1437, 1478, 1438, 1451, 1479, 1439, 1453, 1488, 1454, 1630, 1458, 1455,
     1490, 1459, 1464, 1491, 1461, 1465, 1462, 1466, 1494, 1463, 1467, 1495,
     1499, 1469, 1510, 1470]
  , [     1655, 1502, 1471, 1800, 1503, 1517, 1662, 1518, 1689, 1522, 1519, 1704,
     1523, 1528, 1705, 1525, 1529, 1526, 1530, 1707, 1527, 1531, 1709, 1744,
     1533, 1817, 1534, 1711, 1746, 1535, 1720, 1747, 1717, 1721, 1718, 1722,
     1750, 1719, 1723, 1751, 1755, 1725, 1766, 1726, 1839, 1758, 1727, 1848,
     1759, 1773, 1849, 1774, 1850, 1778, 1775, 1851, 1779, 1784, 1853, 1781,
     1785, 1782, 1786, 1855]
  , [     1783, 1787, 1901, 1928, 1789, 1925, 1790, 1903, 1930, 1791, 1912, 1931,
     1909, 1913, 1910, 1914, 1934, 1911, 1915, 1935]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 468,
    maskSum lsU (getMask i) = i + 71 := by decide

theorem M_ok : ∀ i ∈ Finset.range 468,
    maskSum lsU (getMask i) = i + 71 := by
  intro i hi
  have hi' : i < 468 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 71 ≤ n → n ≤ 538 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 71), ?_⟩
  have h := M_ok (n - 71) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 71 ≤ n → n + 71 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 71 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 71 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (71 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35819
