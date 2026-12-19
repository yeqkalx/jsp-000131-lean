import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 10, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 10, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `443` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·102 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351018

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 10, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 102

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (18, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (18, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5), (18, 2), (5, 4), (3, 6), (10, 3),
   (3, 7), (5, 5), (18, 3), (3, 8), (10, 4),
   (5, 6), (3, 9), (3, 10), (5, 7), (10, 5),
   (18, 4), (3, 11), (5, 8), (3, 12), (10, 6),
   (3, 13), (18, 5), (5, 9), (3, 14), (5, 10),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 544 + 102 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     145, 141, 146, 142, 160, 147, 143, 152, 264, 149, 153, 150,
     154, 164, 151, 155, 156, 169, 166, 157, 198, 158, 171, 172,
     159, 177, 173, 178, 174, 210, 179, 175, 184, 207, 181, 185,
     182, 186, 214, 183, 187, 188, 219, 220, 189, 230, 190, 302,
     222, 191, 236, 223, 241, 237, 242, 238, 314, 243, 239, 248,
     316, 245, 249, 246]
  , [     250, 318, 247, 251, 252, 364, 351, 253, 365, 254, 366, 559,
     255, 367, 376, 384, 373, 377, 374, 378, 386, 375, 379, 380,
     388, 392, 381, 389, 382, 390, 394, 383, 391, 395, 396, 622,
     401, 397, 402, 398, 416, 403, 399, 408, 634, 405, 409, 406,
     410, 420, 407, 411, 412, 425, 422, 413, 454, 414, 427, 428,
     415, 433, 429, 434]
  , [     430, 466, 435, 431, 440, 463, 437, 441, 438, 442, 470, 439,
     443, 444, 475, 476, 445, 486, 446, 683, 478, 447, 492, 479,
     497, 493, 498, 494, 687, 499, 495, 504, 697, 501, 505, 502,
     506, 699, 503, 507, 508, 701, 742, 509, 814, 510, 703, 748,
     511, 753, 749, 754, 750, 826, 755, 751, 760, 828, 757, 761,
     758, 762, 830, 759]
  , [     763, 764, 876, 863, 765, 877, 766, 878, 1110, 767, 879, 888,
     896, 885, 889, 886, 890, 898, 887, 891, 892, 900, 904, 893,
     901, 894, 902, 906, 895, 903, 907, 908, 1145, 913, 909, 914,
     910, 928, 915, 911, 920, 1149, 917, 921, 918, 922, 932, 919,
     923, 924, 937, 934, 925, 966, 926, 939, 940, 927, 945, 941,
     946, 942, 978, 947]
  , [     943, 952, 975, 949, 953, 950, 954, 982, 951, 955, 956, 987,
     988, 957, 998, 958, 1234, 990, 959, 1004, 991, 1009, 1005, 1010,
     1006, 1238, 1011, 1007, 1016, 1243, 1013, 1017, 1014, 1018, 1326, 1015,
     1019, 1020, 1247, 1265, 1021, 1266, 1022, 1338, 1267, 1023, 1272, 1340,
     1269, 1273, 1270, 1274, 1342, 1271, 1275, 1276, 1388, 1375, 1277, 1389,
     1278, 1390, 1583, 1279]
  , [     1391, 1400, 1408, 1397, 1401, 1398, 1402, 1410, 1399, 1403, 1404, 1412,
     1416, 1405, 1413, 1406, 1414, 1418, 1407, 1415, 1419, 1420, 1646, 1425,
     1421, 1426, 1422, 1440, 1427, 1423, 1432, 1658, 1429, 1433, 1430, 1434,
     1444, 1431, 1435, 1436, 1449, 1446, 1437, 1478, 1438, 1451, 1452, 1439,
     1457, 1453, 1458, 1454, 1490, 1459, 1455, 1464, 1487, 1461, 1465, 1462,
     1466, 1494, 1463, 1467]
  , [     1468, 1499, 1500, 1469, 1510, 1470, 1707, 1502, 1471, 1516, 1503, 1521,
     1517, 1522, 1518, 1711, 1523, 1519, 1528, 1721, 1525, 1529, 1526, 1530,
     1723, 1527, 1531, 1532, 1725, 1766, 1533, 1838, 1534, 1727, 1772, 1535,
     1777, 1773, 1778, 1774, 1850, 1779, 1775, 1784, 1852, 1781, 1785, 1782,
     1786, 1854, 1783, 1787, 1788, 1900, 1887, 1789, 1901, 1790, 1902]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 443,
    maskSum lsU (getMask i) = i + 102 := by decide

theorem M_ok : ∀ i ∈ Finset.range 443,
    maskSum lsU (getMask i) = i + 102 := by
  intro i hi
  have hi' : i < 443 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 102 ≤ n → n ≤ 544 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 102), ?_⟩
  have h := M_ok (n - 102) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 102 ≤ n → n + 102 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 102 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 102 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (102 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351018
