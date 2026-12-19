import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 17, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 17, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `407` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·98 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 17, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 98

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (17, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (17, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (17, 2), (18, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (8, 4), (17, 3), (18, 3),
   (3, 8), (11, 4), (3, 9), (8, 5), (3, 10),
   (17, 4), (18, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (17, 5), (3, 13), (11, 6), (18, 5),
   (8, 7), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 504 + 98 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     150, 166, 154, 151, 167, 155, 157, 173, 274, 178, 180, 158,
     174, 181, 159, 175, 205, 278, 182, 212, 186, 183, 213, 187,
     189, 233, 306, 214, 230, 190, 215, 231, 191, 221, 237, 310,
     242, 244, 222, 238, 245, 223, 239, 519, 342, 246, 318, 250,
     247, 319, 251, 253, 533, 370, 372, 350, 254, 373, 351, 255,
     535, 393, 374, 541]
  , [     378, 375, 394, 379, 381, 395, 397, 543, 402, 382, 420, 398,
     383, 421, 399, 425, 571, 406, 422, 410, 407, 423, 411, 413,
     429, 575, 434, 436, 414, 430, 437, 415, 431, 461, 607, 438,
     468, 442, 439, 469, 443, 445, 489, 635, 470, 486, 446, 471,
     487, 447, 477, 493, 639, 498, 500, 478, 494, 501, 479, 495,
     663, 679, 502, 669]
  , [     506, 503, 690, 507, 509, 686, 693, 671, 687, 510, 790, 694,
     511, 698, 695, 725, 699, 701, 745, 818, 726, 742, 702, 727,
     743, 703, 733, 749, 822, 754, 756, 734, 750, 757, 735, 751,
     1034, 854, 758, 830, 762, 759, 831, 763, 765, 1038, 882, 884,
     862, 766, 885, 863, 767, 1050, 905, 886, 1051, 890, 887, 906,
     891, 893, 907, 909]
  , [     1077, 914, 894, 932, 910, 895, 933, 911, 937, 1109, 918, 934,
     922, 919, 935, 923, 925, 941, 1127, 946, 948, 926, 942, 949,
     927, 943, 973, 1141, 950, 980, 954, 951, 981, 955, 957, 1001,
     1162, 982, 998, 958, 983, 999, 959, 989, 1005, 1166, 1010, 1012,
     990, 1006, 1013, 991, 1007, 1178, 1175, 1014, 1179, 1018, 1015, 1298,
     1019, 1021, 1182, 1198]
  , [     1205, 1183, 1022, 1229, 1302, 1023, 1236, 1210, 1207, 1237, 1211, 1213,
     1257, 1330, 1238, 1254, 1214, 1239, 1255, 1215, 1245, 1261, 1334, 1266,
     1268, 1246, 1262, 1269, 1247, 1263, 1543, 1366, 1270, 1342, 1274, 1271,
     1343, 1275, 1277, 1557, 1394, 1396, 1374, 1278, 1397, 1375, 1279, 1559,
     1417, 1398, 1565, 1402, 1399, 1418, 1403, 1405, 1419, 1421, 1567, 1426,
     1406, 1444, 1422, 1407]
  , [     1445, 1423, 1449, 1595, 1430, 1446, 1434, 1431, 1447, 1435, 1437, 1453,
     1599, 1458, 1460, 1438, 1454, 1461, 1439, 1455, 1485, 1631, 1462, 1492,
     1466, 1463, 1493, 1467, 1469, 1513, 1659, 1494, 1510, 1470, 1495, 1511,
     1471, 1501, 1517, 1663, 1522, 1524, 1502, 1518, 1525, 1503, 1519, 1687,
     1703, 1526, 1693, 1530, 1527, 1714, 1531, 1533, 1710, 1717, 1695, 1711,
     1534, 1814, 1718, 1535]
  , [     1722, 1719, 1749, 1723, 1725, 1769, 1842, 1750, 1766, 1726, 1751, 1767,
     1727, 1757, 1773, 1846, 1778, 1780, 1758, 1774, 1781, 1759, 1775]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 407,
    maskSum lsU (getMask i) = i + 98 := by decide

theorem M_ok : ∀ i ∈ Finset.range 407,
    maskSum lsU (getMask i) = i + 98 := by
  intro i hi
  have hi' : i < 407 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 98 ≤ n → n ≤ 504 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 98), ?_⟩
  have h := M_ok (n - 98) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 98 ≤ n → n + 98 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 98 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 98 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (98 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111718
