import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 9, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 9, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `414` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·106 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35917

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 9, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 106

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (17, 1),
   (5, 2), (3, 3), (3, 4), (9, 2), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (17, 1),
   (5, 2), (3, 3), (3, 4), (9, 2), (5, 3),
   (3, 5), (17, 2), (5, 4), (3, 6), (9, 3),
   (3, 7), (5, 5), (17, 3), (3, 8), (9, 4),
   (5, 6), (3, 9), (3, 10), (9, 5), (5, 7),
   (17, 4), (3, 11), (5, 8), (3, 12), (9, 6),
   (17, 5), (3, 13), (5, 9), (3, 14), (9, 7),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 519 + 106 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     147, 143, 192, 161, 149, 162, 150, 194, 163, 151, 156, 196,
     165, 157, 166, 158, 198, 167, 159, 199, 177, 173, 178, 174,
     210, 179, 175, 211, 207, 181, 225, 182, 226, 214, 183, 188,
     215, 220, 189, 229, 190, 230, 222, 191, 231, 223, 576, 241,
     237, 242, 238, 578, 243, 239, 540, 580, 245, 541, 246, 385,
     582, 247, 252, 583]
  , [     387, 253, 562, 254, 389, 563, 255, 595, 591, 391, 396, 566,
     401, 397, 402, 398, 599, 403, 399, 448, 417, 405, 418, 406,
     450, 419, 407, 412, 452, 421, 413, 422, 414, 454, 423, 415,
     455, 433, 429, 434, 430, 466, 435, 431, 467, 463, 437, 481,
     438, 482, 470, 439, 444, 471, 476, 445, 485, 446, 486, 478,
     447, 487, 479, 704]
  , [     497, 493, 498, 494, 706, 499, 495, 668, 708, 501, 669, 502,
     670, 710, 503, 508, 711, 689, 509, 690, 510, 722, 691, 511,
     723, 719, 693, 737, 694, 738, 726, 695, 700, 727, 732, 701,
     741, 702, 742, 734, 703, 743, 735, 1047, 753, 749, 754, 750,
     1062, 755, 751, 1063, 1055, 757, 1073, 758, 897, 1070, 759, 764,
     1071, 899, 765, 1077]
  , [     766, 901, 1122, 767, 1079, 1084, 903, 908, 1085, 913, 909, 914,
     910, 1087, 915, 911, 960, 929, 917, 930, 918, 962, 931, 919,
     924, 964, 933, 925, 934, 926, 966, 935, 927, 967, 945, 941,
     946, 942, 978, 947, 943, 979, 975, 949, 993, 950, 994, 982,
     951, 956, 983, 988, 957, 997, 958, 998, 990, 959, 999, 991,
     1175, 1009, 1005, 1010]
  , [     1006, 1190, 1011, 1007, 1191, 1183, 1013, 1201, 1014, 1202, 1198, 1015,
     1020, 1199, 1235, 1021, 1205, 1022, 1206, 1250, 1023, 1207, 1212, 1239,
     1244, 1213, 1253, 1214, 1254, 1246, 1215, 1255, 1247, 1600, 1265, 1261,
     1266, 1262, 1602, 1267, 1263, 1564, 1604, 1269, 1565, 1270, 1409, 1606,
     1271, 1276, 1607, 1411, 1277, 1586, 1278, 1413, 1587, 1279, 1619, 1615,
     1415, 1420, 1590, 1425]
  , [     1421, 1426, 1422, 1623, 1427, 1423, 1472, 1441, 1429, 1442, 1430, 1474,
     1443, 1431, 1436, 1476, 1445, 1437, 1446, 1438, 1478, 1447, 1439, 1479,
     1457, 1453, 1458, 1454, 1490, 1459, 1455, 1491, 1487, 1461, 1505, 1462,
     1506, 1494, 1463, 1468, 1495, 1500, 1469, 1509, 1470, 1510, 1502, 1471,
     1511, 1503, 1728, 1521, 1517, 1522, 1518, 1730, 1523, 1519, 1692, 1732,
     1525, 1693, 1526, 1694]
  , [     1734, 1527, 1532, 1735, 1713, 1533, 1714, 1534, 1746, 1715, 1535, 1747,
     1743, 1717, 1761, 1718, 1762, 1750, 1719, 1724, 1751, 1756, 1725, 1765,
     1726, 1766, 1758, 1727, 1767, 1759]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 414,
    maskSum lsU (getMask i) = i + 106 := by decide

theorem M_ok : ∀ i ∈ Finset.range 414,
    maskSum lsU (getMask i) = i + 106 := by
  intro i hi
  have hi' : i < 414 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 106 ≤ n → n ≤ 519 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 106), ?_⟩
  have h := M_ok (n - 106) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 106 ≤ n → n + 106 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 106 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 106 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (106 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35917
