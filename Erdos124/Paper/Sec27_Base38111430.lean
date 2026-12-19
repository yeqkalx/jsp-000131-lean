import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 14, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 14, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `371` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·97 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111430

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 14, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 97

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (14, 1),
   (3, 3), (30, 1), (8, 2), (3, 4), (11, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (14, 1),
   (3, 3), (30, 1), (8, 2), (3, 4), (11, 2),
   (14, 2), (3, 5), (8, 3), (3, 6), (30, 2),
   (11, 3), (3, 7), (14, 3), (8, 4), (3, 8),
   (11, 4), (3, 9), (30, 3), (8, 5), (14, 4),
   (3, 10), (11, 5), (3, 11), (8, 6), (3, 12),
   (14, 5), (30, 4), (3, 13), (11, 6), (8, 7),
   (3, 14), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 467 + 97 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     154, 151, 126, 155, 157, 127, 165, 269, 169, 158, 277, 166,
     159, 170, 167, 271, 171, 173, 279, 179, 181, 285, 174, 213,
     224, 175, 286, 186, 183, 287, 187, 189, 226, 219, 221, 227,
     190, 309, 233, 191, 341, 230, 223, 234, 231, 311, 235, 237,
     317, 243, 245, 349, 238, 318, 545, 239, 319, 250, 247, 351,
     251, 253, 393, 363]
  , [     365, 390, 254, 373, 391, 255, 395, 397, 367, 403, 378, 375,
     398, 379, 381, 399, 597, 410, 407, 382, 411, 413, 383, 421,
     573, 425, 414, 605, 422, 415, 426, 423, 575, 427, 429, 607,
     435, 437, 649, 430, 469, 480, 431, 629, 442, 439, 651, 443,
     445, 482, 475, 477, 483, 446, 637, 489, 447, 666, 486, 479,
     490, 487, 639, 491]
  , [     493, 681, 499, 501, 678, 494, 682, 679, 495, 683, 506, 503,
     691, 507, 509, 686, 725, 736, 687, 510, 698, 695, 511, 699,
     701, 738, 731, 733, 739, 702, 821, 745, 703, 853, 742, 735,
     746, 743, 823, 747, 749, 829, 755, 757, 861, 750, 830, 1130,
     751, 831, 762, 759, 863, 763, 765, 905, 875, 877, 902, 766,
     885, 903, 767, 907]
  , [     909, 879, 915, 890, 887, 910, 891, 893, 911, 1151, 922, 919,
     894, 923, 925, 895, 933, 1194, 937, 926, 1195, 934, 927, 938,
     935, 1309, 939, 941, 1248, 947, 949, 1210, 942, 981, 992, 943,
     1250, 954, 951, 1251, 955, 957, 994, 987, 989, 995, 958, 1258,
     1001, 959, 1259, 998, 991, 1002, 999, 1373, 1003, 1005, 1569, 1011,
     1013, 1274, 1006, 1375]
  , [     1275, 1007, 1417, 1018, 1015, 1414, 1019, 1021, 1415, 1279, 1419, 1421,
     1022, 1427, 1402, 1023, 1422, 1403, 1405, 1423, 1621, 1434, 1431, 1406,
     1435, 1437, 1407, 1445, 1597, 1449, 1438, 1629, 1446, 1439, 1450, 1447,
     1599, 1451, 1453, 1631, 1459, 1461, 1673, 1454, 1493, 1504, 1455, 1653,
     1466, 1463, 1675, 1467, 1469, 1506, 1499, 1501, 1507, 1470, 1661, 1513,
     1471, 1690, 1510, 1503]
  , [     1514, 1511, 1663, 1515, 1517, 1705, 1523, 1525, 1702, 1518, 1706, 1703,
     1519, 1707, 1530, 1527, 1715, 1531, 1533, 1710, 1749, 1760, 1711, 1534,
     1722, 1719, 1535, 1723, 1725, 1762, 1755, 1757, 1763, 1726, 1845, 1769,
     1727, 1877, 1766, 1759, 1770, 1767, 1847, 1771, 1773, 1853, 1779, 1781,
     1885, 1774, 1854]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 371,
    maskSum lsU (getMask i) = i + 97 := by decide

theorem M_ok : ∀ i ∈ Finset.range 371,
    maskSum lsU (getMask i) = i + 97 := by
  intro i hi
  have hi' : i < 371 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 97 ≤ n → n ≤ 467 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 97), ?_⟩
  have h := M_ok (n - 97) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 97 ≤ n → n + 97 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 97 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 97 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (97 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111430
