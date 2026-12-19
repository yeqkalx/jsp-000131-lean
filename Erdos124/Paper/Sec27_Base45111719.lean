import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 17, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 17, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `426` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·119 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111719

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 17, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 119

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (17, 1),
   (19, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (17, 1),
   (19, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4), (17, 2), (19, 2), (5, 4), (4, 5),
   (11, 3), (5, 5), (4, 6), (17, 3), (19, 3),
   (11, 4), (5, 6), (4, 7), (4, 8), (5, 7),
   (17, 4), (19, 4), (11, 5), (4, 9), (5, 8),
   (4, 10), (17, 5), (11, 6), (5, 9), (19, 5),
   (4, 11), (5, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 544 + 119 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     175, 183, 186, 214, 229, 230, 187, 215, 188, 231, 234, 242,
     189, 190, 220, 243, 236, 191, 221, 222, 237, 238, 246, 223,
     274, 239, 247, 250, 275, 268, 276, 251, 292, 252, 270, 278,
     293, 253, 254, 279, 282, 295, 255, 306, 283, 551, 284, 307,
     300, 308, 285, 286, 301, 302, 310, 287, 557, 303, 311, 314,
     342, 357, 358, 315]
  , [     343, 316, 359, 362, 370, 317, 318, 348, 371, 364, 319, 349,
     350, 365, 366, 374, 351, 389, 367, 375, 378, 416, 391, 394,
     379, 417, 380, 395, 403, 396, 381, 382, 420, 397, 398, 383,
     421, 422, 399, 407, 410, 423, 426, 434, 411, 679, 412, 435,
     428, 436, 413, 414, 429, 430, 438, 415, 685, 431, 439, 442,
     470, 485, 486, 443]
  , [     471, 444, 487, 490, 498, 445, 446, 476, 499, 492, 447, 477,
     478, 493, 494, 502, 479, 749, 495, 503, 506, 786, 751, 759,
     507, 787, 508, 788, 763, 804, 509, 510, 790, 805, 765, 511,
     791, 794, 807, 767, 818, 795, 1046, 796, 819, 812, 820, 797,
     798, 813, 814, 822, 799, 1052, 815, 823, 826, 854, 869, 870,
     827, 855, 828, 871]
  , [     874, 882, 829, 830, 860, 883, 876, 831, 861, 862, 877, 878,
     886, 863, 901, 879, 887, 890, 928, 903, 906, 891, 929, 892,
     907, 915, 908, 893, 894, 932, 909, 910, 895, 933, 934, 911,
     919, 922, 935, 938, 946, 923, 1151, 924, 947, 940, 948, 925,
     926, 941, 942, 950, 927, 1180, 943, 951, 954, 982, 997, 998,
     955, 983, 956, 999]
  , [     1002, 1010, 957, 958, 988, 1011, 1004, 959, 989, 990, 1005, 1006,
     1014, 991, 1244, 1007, 1015, 1018, 1245, 1246, 1261, 1019, 1270, 1020,
     1298, 1263, 1271, 1021, 1022, 1292, 1300, 1275, 1023, 1276, 1294, 1302,
     1317, 1277, 1278, 1303, 1306, 1319, 1279, 1330, 1307, 1575, 1308, 1331,
     1324, 1332, 1309, 1310, 1325, 1326, 1334, 1311, 1581, 1327, 1335, 1338,
     1366, 1381, 1382, 1339]
  , [     1367, 1340, 1383, 1386, 1394, 1341, 1342, 1372, 1395, 1388, 1343, 1373,
     1374, 1389, 1390, 1398, 1375, 1413, 1391, 1399, 1402, 1440, 1415, 1418,
     1403, 1441, 1404, 1419, 1427, 1420, 1405, 1406, 1444, 1421, 1422, 1407,
     1445, 1446, 1423, 1431, 1434, 1447, 1450, 1458, 1435, 1703, 1436, 1459,
     1452, 1460, 1437, 1438, 1453, 1454, 1462, 1439, 1709, 1455, 1463, 1466,
     1494, 1509, 1510, 1467]
  , [     1495, 1468, 1511, 1514, 1522, 1469, 1470, 1500, 1523, 1516, 1471, 1501,
     1502, 1517, 1518, 1526, 1503, 1773, 1519, 1527, 1530, 1810, 1775, 1783,
     1531, 1811, 1532, 1812, 1787, 1828, 1533, 1534, 1814, 1829, 1789, 1535,
     1815, 1818, 1831, 1791, 1842, 1819]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 426,
    maskSum lsU (getMask i) = i + 119 := by decide

theorem M_ok : ∀ i ∈ Finset.range 426,
    maskSum lsU (getMask i) = i + 119 := by
  intro i hi
  have hi' : i < 426 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 119 ≤ n → n ≤ 544 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 119), ?_⟩
  have h := M_ok (n - 119) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 119 ≤ n → n + 119 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 119 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 119 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (119 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111719
