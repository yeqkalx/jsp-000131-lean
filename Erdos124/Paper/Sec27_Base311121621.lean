import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 11, 12, 16, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 11, 12, 16, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `457` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·116 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base311121621

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 11, 12, 16, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 116

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (16, 1),
   (21, 1), (3, 3), (3, 4), (11, 2), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (16, 1),
   (21, 1), (3, 3), (3, 4), (11, 2), (12, 2),
   (3, 5), (16, 2), (21, 2), (3, 6), (11, 3),
   (12, 3), (3, 7), (16, 3), (3, 8), (21, 3),
   (11, 4), (3, 9), (12, 4), (3, 10), (16, 4),
   (11, 5), (3, 11), (21, 4), (12, 5), (3, 12),
   (16, 5), (3, 13), (11, 6), (12, 6), (21, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 572 + 116 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 150, 154, 196, 151, 155, 166, 157, 208, 167, 171, 178,
     173, 158, 179, 199, 159, 185, 174, 212, 211, 175, 182, 186,
     206, 183, 187, 207, 189, 218, 274, 215, 219, 230, 190, 277,
     231, 191, 242, 237, 222, 243, 282, 223, 249, 238, 294, 285,
     239, 246, 250, 306, 247, 251, 307, 253, 287, 313, 302, 340,
     339, 254, 310, 314]
  , [     255, 311, 315, 335, 317, 346, 541, 343, 347, 358, 318, 557,
     359, 319, 370, 365, 350, 371, 596, 351, 377, 366, 384, 590,
     367, 374, 378, 573, 375, 379, 599, 381, 614, 388, 387, 615,
     389, 382, 400, 606, 383, 401, 390, 394, 622, 391, 395, 402,
     397, 404, 403, 631, 405, 409, 398, 419, 644, 399, 406, 410,
     452, 407, 411, 422]
  , [     413, 464, 423, 427, 434, 429, 414, 435, 455, 415, 441, 430,
     468, 467, 431, 438, 442, 462, 439, 443, 463, 445, 474, 669,
     471, 475, 486, 446, 685, 487, 447, 498, 493, 478, 499, 724,
     479, 505, 494, 698, 718, 495, 502, 506, 701, 503, 507, 727,
     509, 742, 702, 789, 743, 703, 510, 749, 734, 511, 794, 735,
     761, 750, 806, 797]
  , [     751, 758, 762, 818, 759, 763, 819, 765, 799, 825, 814, 852,
     851, 766, 822, 826, 767, 823, 827, 847, 829, 858, 1143, 855,
     859, 870, 830, 1156, 871, 831, 882, 877, 862, 883, 1151, 863,
     889, 878, 896, 1159, 879, 886, 890, 1172, 887, 891, 1173, 893,
     1166, 900, 899, 1167, 901, 894, 912, 1175, 895, 913, 902, 906,
     1191, 903, 907, 914]
  , [     909, 916, 915, 1183, 917, 921, 910, 931, 1199, 911, 918, 922,
     964, 919, 923, 934, 925, 976, 935, 939, 946, 941, 926, 947,
     967, 927, 953, 942, 980, 979, 943, 950, 954, 974, 951, 955,
     975, 957, 986, 1271, 983, 987, 998, 958, 1337, 999, 959, 1010,
     1005, 990, 1011, 1279, 991, 1017, 1006, 1341, 1370, 1007, 1014, 1018,
     1382, 1015, 1019, 1383]
  , [     1021, 1394, 1389, 1374, 1395, 1620, 1022, 1401, 1390, 1023, 1614, 1391,
     1398, 1402, 1597, 1399, 1403, 1623, 1405, 1638, 1412, 1411, 1639, 1413,
     1406, 1424, 1630, 1407, 1425, 1414, 1418, 1646, 1415, 1419, 1426, 1421,
     1428, 1427, 1655, 1429, 1433, 1422, 1443, 1668, 1423, 1430, 1434, 1476,
     1431, 1435, 1446, 1437, 1488, 1447, 1451, 1458, 1453, 1438, 1459, 1479,
     1439, 1465, 1454, 1492]
  , [     1491, 1455, 1462, 1466, 1486, 1463, 1467, 1487, 1469, 1498, 1693, 1495,
     1499, 1510, 1470, 1709, 1511, 1471, 1522, 1517, 1502, 1523, 1748, 1503,
     1529, 1518, 1722, 1742, 1519, 1526, 1530, 1725, 1527, 1531, 1751, 1533,
     1766, 1726, 1813, 1767, 1727, 1534, 1773, 1758, 1535, 1818, 1759, 1785,
     1774, 1830, 1821, 1775, 1782, 1786, 1842, 1783, 1787, 1843, 1789, 1823,
     1849, 1838, 1876, 1875]
  , [     1790, 1846, 1850, 1791, 1847, 1851, 1871, 1853, 1882]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 457,
    maskSum lsU (getMask i) = i + 116 := by decide

theorem M_ok : ∀ i ∈ Finset.range 457,
    maskSum lsU (getMask i) = i + 116 := by
  intro i hi
  have hi' : i < 457 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 116 ≤ n → n ≤ 572 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 116), ?_⟩
  have h := M_ok (n - 116) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 116 ≤ n → n + 116 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 116 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 116 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (116 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base311121621
