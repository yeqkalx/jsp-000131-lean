import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 10, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 10, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `435` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·105 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351016

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 10, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 105

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (16, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (10, 1), (16, 1),
   (5, 2), (3, 3), (3, 4), (10, 2), (5, 3),
   (3, 5), (16, 2), (5, 4), (3, 6), (10, 3),
   (3, 7), (5, 5), (16, 3), (3, 8), (10, 4),
   (5, 6), (3, 9), (3, 10), (16, 4), (5, 7),
   (10, 5), (3, 11), (5, 8), (3, 12), (10, 6),
   (16, 5), (3, 13), (5, 9), (3, 14), (5, 10),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 539 + 105 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     142, 148, 152, 143, 149, 153, 150, 154, 194, 151, 155, 156,
     196, 165, 157, 166, 158, 176, 167, 159, 172, 203, 178, 173,
     210, 174, 180, 184, 175, 181, 185, 182, 186, 214, 183, 187,
     188, 219, 220, 189, 229, 190, 230, 222, 191, 231, 223, 236,
     309, 242, 237, 314, 238, 244, 248, 239, 245, 249, 246, 250,
     318, 247, 251, 252]
  , [     359, 351, 253, 557, 254, 365, 564, 255, 372, 376, 367, 373,
     377, 374, 378, 385, 375, 379, 380, 573, 387, 381, 392, 382,
     389, 393, 383, 394, 400, 391, 395, 396, 622, 402, 397, 623,
     398, 404, 408, 399, 405, 409, 406, 410, 450, 407, 411, 412,
     452, 421, 413, 422, 414, 432, 423, 415, 428, 459, 434, 429,
     466, 430, 436, 440]
  , [     431, 437, 441, 438, 442, 470, 439, 443, 444, 475, 476, 445,
     485, 446, 486, 478, 447, 487, 479, 492, 685, 498, 493, 692,
     494, 500, 504, 495, 501, 505, 502, 506, 699, 503, 507, 508,
     701, 741, 509, 742, 510, 703, 743, 511, 748, 821, 754, 749,
     826, 750, 756, 760, 751, 757, 761, 758, 762, 830, 759, 763,
     764, 871, 863, 765]
  , [     1081, 766, 877, 1110, 767, 884, 888, 879, 885, 889, 886, 890,
     897, 887, 891, 892, 1119, 899, 893, 904, 894, 901, 905, 895,
     906, 912, 903, 907, 908, 1146, 914, 909, 1147, 910, 916, 920,
     911, 917, 921, 918, 922, 962, 919, 923, 924, 964, 933, 925,
     934, 926, 944, 935, 927, 940, 971, 946, 941, 978, 942, 948,
     952, 943, 949, 953]
  , [     950, 954, 982, 951, 955, 956, 987, 988, 957, 997, 958, 998,
     990, 959, 999, 991, 1004, 1209, 1010, 1005, 1238, 1006, 1012, 1016,
     1007, 1013, 1017, 1014, 1018, 1254, 1015, 1019, 1020, 1247, 1260, 1021,
     1266, 1022, 1338, 1262, 1023, 1272, 1263, 1269, 1273, 1270, 1274, 1342,
     1271, 1275, 1276, 1383, 1375, 1277, 1581, 1278, 1389, 1588, 1279, 1396,
     1400, 1391, 1397, 1401]
  , [     1398, 1402, 1409, 1399, 1403, 1404, 1597, 1411, 1405, 1416, 1406, 1413,
     1417, 1407, 1418, 1424, 1415, 1419, 1420, 1646, 1426, 1421, 1647, 1422,
     1428, 1432, 1423, 1429, 1433, 1430, 1434, 1474, 1431, 1435, 1436, 1476,
     1445, 1437, 1446, 1438, 1456, 1447, 1439, 1452, 1483, 1458, 1453, 1490,
     1454, 1460, 1464, 1455, 1461, 1465, 1462, 1466, 1494, 1463, 1467, 1468,
     1499, 1500, 1469, 1509]
  , [     1470, 1510, 1502, 1471, 1511, 1503, 1516, 1709, 1522, 1517, 1716, 1518,
     1524, 1528, 1519, 1525, 1529, 1526, 1530, 1723, 1527, 1531, 1532, 1725,
     1765, 1533, 1766, 1534, 1727, 1767, 1535, 1772, 1845, 1778, 1773, 1850,
     1774, 1780, 1784, 1775, 1781, 1785, 1782, 1786, 1854, 1783, 1787, 1788,
     1895, 1887, 1789]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 435,
    maskSum lsU (getMask i) = i + 105 := by decide

theorem M_ok : ∀ i ∈ Finset.range 435,
    maskSum lsU (getMask i) = i + 105 := by
  intro i hi
  have hi' : i < 435 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 105 ≤ n → n ≤ 539 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 105), ?_⟩
  have h := M_ok (n - 105) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 105 ≤ n → n + 105 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 105 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 105 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (105 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351016
