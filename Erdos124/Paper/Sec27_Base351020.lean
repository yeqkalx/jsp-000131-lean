import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 10, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 10, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `433` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·108 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351020

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 10, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 108

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (20, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (20, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5), (20, 2), (5, 4), (3, 6), (10, 3),
   (3, 7), (5, 5), (3, 8), (20, 3), (10, 4),
   (5, 6), (3, 9), (3, 10), (5, 7), (10, 5),
   (20, 4), (3, 11), (5, 8), (3, 12), (10, 6),
   (3, 13), (5, 9), (20, 5), (3, 14), (5, 10),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 540 + 108 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 147, 148, 152, 261, 149, 153, 150, 154, 196, 151, 155,
     156, 170, 198, 157, 171, 158, 176, 204, 159, 177, 174, 178,
     206, 175, 179, 180, 184, 212, 181, 185, 182, 186, 214, 183,
     187, 188, 219, 220, 189, 302, 190, 235, 222, 191, 308, 223,
     241, 238, 242, 310, 239, 243, 244, 248, 316, 245, 249, 246,
     250, 318, 247, 251]
  , [     252, 561, 351, 253, 366, 254, 563, 367, 255, 372, 376, 569,
     373, 377, 374, 378, 571, 375, 379, 380, 573, 389, 381, 390,
     382, 575, 391, 383, 396, 400, 626, 397, 401, 398, 402, 632,
     399, 403, 404, 408, 634, 405, 409, 406, 410, 452, 407, 411,
     412, 426, 454, 413, 427, 414, 432, 460, 415, 433, 430, 434,
     462, 431, 435, 436]
  , [     440, 468, 437, 441, 438, 442, 470, 439, 443, 444, 475, 476,
     445, 683, 446, 491, 478, 447, 689, 479, 497, 494, 498, 691,
     495, 499, 500, 504, 697, 501, 505, 502, 506, 699, 503, 507,
     508, 701, 814, 509, 747, 510, 703, 820, 511, 753, 750, 754,
     822, 751, 755, 756, 760, 828, 757, 761, 758, 762, 830, 759,
     763, 764, 1080, 863]
  , [     765, 878, 766, 1082, 879, 767, 884, 888, 1115, 885, 889, 886,
     890, 1131, 887, 891, 892, 1119, 901, 893, 902, 894, 1135, 903,
     895, 908, 912, 1141, 909, 913, 910, 914, 1143, 911, 915, 916,
     920, 1149, 917, 921, 918, 922, 964, 919, 923, 924, 938, 966,
     925, 939, 926, 944, 972, 927, 945, 942, 946, 974, 943, 947,
     948, 952, 980, 949]
  , [     953, 950, 954, 982, 951, 955, 956, 987, 988, 957, 1202, 958,
     1003, 990, 959, 1208, 991, 1009, 1006, 1010, 1210, 1007, 1011, 1012,
     1016, 1243, 1013, 1017, 1014, 1018, 1259, 1015, 1019, 1020, 1247, 1265,
     1021, 1266, 1022, 1263, 1267, 1023, 1272, 1340, 1269, 1273, 1270, 1274,
     1342, 1271, 1275, 1276, 1585, 1375, 1277, 1390, 1278, 1587, 1391, 1279,
     1396, 1400, 1593, 1397]
  , [     1401, 1398, 1402, 1595, 1399, 1403, 1404, 1597, 1413, 1405, 1414, 1406,
     1599, 1415, 1407, 1420, 1424, 1650, 1421, 1425, 1422, 1426, 1656, 1423,
     1427, 1428, 1432, 1658, 1429, 1433, 1430, 1434, 1476, 1431, 1435, 1436,
     1450, 1478, 1437, 1451, 1438, 1456, 1484, 1439, 1457, 1454, 1458, 1486,
     1455, 1459, 1460, 1464, 1492, 1461, 1465, 1462, 1466, 1494, 1463, 1467,
     1468, 1499, 1500, 1469]
  , [     1707, 1470, 1515, 1502, 1471, 1713, 1503, 1521, 1518, 1522, 1715, 1519,
     1523, 1524, 1528, 1721, 1525, 1529, 1526, 1530, 1723, 1527, 1531, 1532,
     1725, 1838, 1533, 1771, 1534, 1727, 1844, 1535, 1777, 1774, 1778, 1846,
     1775, 1779, 1780, 1784, 1852, 1781, 1785, 1782, 1786, 1854, 1783, 1787,
     1788]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 433,
    maskSum lsU (getMask i) = i + 108 := by decide

theorem M_ok : ∀ i ∈ Finset.range 433,
    maskSum lsU (getMask i) = i + 108 := by
  intro i hi
  have hi' : i < 433 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 108 ≤ n → n ≤ 540 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base351020
