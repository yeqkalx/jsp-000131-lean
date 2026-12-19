import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 12, 15, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 12, 15, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `381` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·136 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45121517

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 12, 15, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 136

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (15, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (5, 3), (12, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (15, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (5, 3), (12, 2),
   (15, 2), (4, 4), (17, 2), (5, 4), (4, 5),
   (12, 3), (5, 5), (15, 3), (4, 6), (17, 3),
   (5, 6), (4, 7), (12, 4), (15, 4), (4, 8),
   (5, 7), (17, 4), (12, 5), (4, 9), (5, 8),
   (15, 5), (4, 10), (17, 5), (5, 9), (12, 6),
   (4, 11), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 516 + 136 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     221, 222, 238, 246, 264, 223, 239, 247, 265, 266, 251, 290,
     513, 252, 275, 291, 268, 253, 254, 322, 269, 270, 255, 294,
     281, 271, 279, 295, 522, 283, 299, 307, 284, 300, 308, 327,
     285, 286, 302, 310, 355, 287, 303, 311, 527, 333, 315, 342,
     358, 316, 335, 343, 359, 317, 318, 363, 371, 348, 319, 372,
     543, 349, 350, 366]
  , [     374, 388, 351, 367, 375, 389, 390, 379, 393, 394, 380, 418,
     604, 395, 381, 382, 396, 404, 420, 383, 397, 398, 406, 422,
     409, 399, 407, 423, 650, 411, 427, 435, 412, 428, 436, 455,
     413, 414, 430, 438, 483, 415, 431, 439, 655, 461, 443, 470,
     486, 444, 463, 471, 487, 445, 446, 491, 499, 476, 447, 500,
     671, 477, 478, 494]
  , [     502, 699, 479, 495, 503, 719, 727, 507, 701, 702, 508, 755,
     732, 703, 509, 510, 733, 734, 750, 511, 776, 735, 751, 759,
     777, 778, 763, 802, 1139, 764, 787, 803, 780, 765, 766, 834,
     781, 782, 767, 806, 793, 783, 791, 807, 1161, 795, 811, 819,
     796, 812, 820, 839, 797, 798, 814, 822, 867, 799, 815, 823,
     1177, 845, 827, 854]
  , [     870, 828, 847, 855, 871, 829, 830, 875, 883, 860, 831, 884,
     1251, 861, 862, 878, 886, 900, 863, 879, 887, 901, 902, 891,
     905, 906, 892, 930, 1267, 907, 893, 894, 908, 916, 932, 895,
     909, 910, 918, 934, 921, 911, 919, 935, 1314, 923, 939, 947,
     924, 940, 948, 967, 925, 926, 942, 950, 995, 927, 943, 951,
     1319, 973, 955, 982]
  , [     998, 956, 975, 983, 999, 957, 958, 1003, 1011, 988, 959, 1012,
     1335, 989, 990, 1006, 1014, 1382, 991, 1007, 1015, 1383, 1341, 1019,
     1387, 1395, 1020, 1343, 1396, 1567, 1021, 1022, 1390, 1398, 1412, 1023,
     1391, 1399, 1413, 1414, 1403, 1417, 1418, 1404, 1442, 1628, 1419, 1405,
     1406, 1420, 1428, 1444, 1407, 1421, 1422, 1430, 1446, 1433, 1423, 1431,
     1447, 1674, 1435, 1451]
  , [     1459, 1436, 1452, 1460, 1479, 1437, 1438, 1454, 1462, 1507, 1439, 1455,
     1463, 1679, 1485, 1467, 1494, 1510, 1468, 1487, 1495, 1511, 1469, 1470,
     1515, 1523, 1500, 1471, 1524, 1695, 1501, 1502, 1518, 1526, 1723, 1503,
     1519, 1527, 1743, 1751, 1531, 1725, 1726, 1532, 1779, 1756, 1727, 1533,
     1534, 1757, 1758, 1774, 1535, 1800, 1759, 1775, 1783, 1801, 1802, 1787,
     1826]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 381,
    maskSum lsU (getMask i) = i + 136 := by decide

theorem M_ok : ∀ i ∈ Finset.range 381,
    maskSum lsU (getMask i) = i + 136 := by
  intro i hi
  have hi' : i < 381 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 136 ≤ n → n ≤ 516 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 136), ?_⟩
  have h := M_ok (n - 136) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 136 ≤ n → n + 136 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 136 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 136 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (136 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45121517
