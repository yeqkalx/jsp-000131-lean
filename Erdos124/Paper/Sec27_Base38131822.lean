import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 13, 18, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 13, 18, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `358` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·150 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38131822

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 13, 18, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 150

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (18, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (18, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (3, 5), (18, 2), (22, 2), (8, 3), (3, 6),
   (3, 7), (13, 3), (8, 4), (18, 3), (3, 8),
   (22, 3), (3, 9), (13, 4), (8, 5), (3, 10),
   (18, 4), (3, 11), (22, 4), (8, 6), (13, 5),
   (3, 12), (3, 13), (18, 5), (8, 7), (3, 14),
   (13, 6), (22, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 507 + 150 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     347, 247, 250, 252, 319, 251, 253, 372, 392, 351, 366, 254,
     390, 367, 255, 374, 394, 396, 375, 378, 380, 402, 379, 381,
     403, 398, 408, 514, 382, 409, 406, 383, 520, 407, 410, 412,
     518, 411, 413, 428, 464, 427, 429, 414, 436, 530, 415, 430,
     440, 468, 431, 441, 438, 472, 534, 439, 442, 444, 538, 443,
     445, 474, 476, 556]
  , [     475, 446, 492, 542, 447, 493, 478, 500, 568, 479, 494, 504,
     566, 495, 505, 502, 570, 572, 503, 506, 508, 602, 507, 509,
     603, 574, 620, 642, 510, 621, 606, 511, 648, 607, 622, 632,
     646, 623, 633, 630, 650, 652, 631, 634, 636, 658, 635, 637,
     659, 654, 664, 1036, 638, 665, 662, 639, 775, 663, 666, 668,
     779, 667, 669, 684]
  , [     720, 683, 685, 670, 692, 783, 671, 686, 696, 724, 687, 697,
     694, 728, 795, 695, 698, 700, 811, 699, 701, 730, 732, 799,
     731, 702, 748, 815, 703, 749, 734, 756, 823, 735, 750, 760,
     827, 751, 761, 758, 1118, 859, 759, 762, 764, 831, 763, 765,
     884, 904, 863, 878, 766, 902, 879, 767, 886, 906, 908, 887,
     890, 892, 914, 891]
  , [     893, 915, 910, 920, 1178, 894, 921, 918, 895, 1196, 919, 922,
     924, 1182, 923, 925, 940, 976, 939, 941, 926, 948, 1206, 927,
     942, 952, 980, 943, 953, 950, 984, 1242, 951, 954, 956, 1214,
     955, 957, 986, 988, 1246, 987, 958, 1004, 1262, 959, 1005, 990,
     1012, 1270, 991, 1006, 1016, 1274, 1007, 1017, 1014, 1277, 1396, 1015,
     1018, 1020, 1278, 1019]
  , [     1021, 1279, 1398, 1418, 1420, 1022, 1402, 1404, 1023, 1403, 1405, 1427,
     1422, 1432, 1538, 1406, 1433, 1430, 1407, 1544, 1431, 1434, 1436, 1542,
     1435, 1437, 1452, 1488, 1451, 1453, 1438, 1460, 1554, 1439, 1454, 1464,
     1492, 1455, 1465, 1462, 1496, 1558, 1463, 1466, 1468, 1562, 1467, 1469,
     1498, 1500, 1580, 1499, 1470, 1516, 1566, 1471, 1517, 1502, 1524, 1592,
     1503, 1518, 1528, 1590]
  , [     1519, 1529, 1526, 1594, 1596, 1527, 1530, 1532, 1626, 1531, 1533, 1627,
     1598, 1644, 1666, 1534, 1645, 1630, 1535, 1672, 1631, 1646, 1656, 1670,
     1647, 1657, 1654, 1674, 1676, 1655, 1658, 1660, 1682, 1659, 1661, 1683,
     1678, 1688]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 358,
    maskSum lsU (getMask i) = i + 150 := by decide

theorem M_ok : ∀ i ∈ Finset.range 358,
    maskSum lsU (getMask i) = i + 150 := by
  intro i hi
  have hi' : i < 358 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 150 ≤ n → n ≤ 507 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 150), ?_⟩
  have h := M_ok (n - 150) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 150 ≤ n → n + 150 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 150 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 150 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (150 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38131822
