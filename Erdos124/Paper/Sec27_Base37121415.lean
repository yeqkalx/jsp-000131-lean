import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `300` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·129 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 129

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (14, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (14, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (14, 2), (15, 2), (3, 5), (7, 3), (3, 6),
   (12, 3), (3, 7), (7, 4), (14, 3), (15, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (14, 4),
   (15, 4), (3, 10), (7, 6), (3, 11), (12, 5),
   (3, 12), (14, 5), (15, 5), (7, 7), (3, 13),
   (12, 6), (3, 14), (7, 8), (14, 6), (15, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 428 + 129 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     253, 331, 316, 315, 254, 317, 357, 255, 345, 318, 335, 369,
     319, 359, 348, 347, 363, 349, 365, 417, 373, 350, 366, 377,
     351, 367, 419, 375, 421, 380, 379, 406, 381, 433, 407, 423,
     382, 411, 427, 383, 429, 533, 437, 414, 430, 441, 415, 431,
     535, 439, 459, 444, 443, 483, 445, 485, 462, 473, 446, 463,
     497, 447, 487, 476]
  , [     475, 491, 477, 493, 573, 501, 478, 494, 505, 479, 495, 575,
     503, 604, 508, 507, 605, 509, 673, 629, 606, 510, 633, 607,
     511, 675, 631, 677, 636, 635, 662, 637, 689, 663, 679, 638,
     667, 683, 639, 685, 1067, 693, 670, 686, 697, 671, 687, 777,
     695, 715, 700, 699, 739, 701, 741, 718, 729, 702, 719, 753,
     703, 743, 732, 731]
  , [     747, 733, 749, 796, 757, 734, 750, 761, 735, 751, 798, 759,
     825, 764, 763, 1189, 765, 843, 828, 827, 766, 829, 869, 767,
     857, 830, 847, 881, 831, 871, 860, 859, 875, 861, 877, 929,
     885, 862, 878, 889, 863, 879, 931, 887, 933, 892, 891, 918,
     893, 945, 919, 935, 894, 923, 939, 895, 941, 1246, 949, 926,
     942, 953, 927, 943]
  , [     1337, 951, 971, 956, 955, 995, 957, 997, 974, 985, 958, 975,
     1009, 959, 999, 988, 987, 1003, 989, 1005, 1387, 1013, 990, 1006,
     1017, 991, 1007, 1401, 1015, 1391, 1020, 1019, 1445, 1021, 1403, 1430,
     1405, 1022, 1431, 1447, 1023, 1435, 1451, 1407, 1453, 1557, 1461, 1438,
     1454, 1465, 1439, 1455, 1559, 1463, 1483, 1468, 1467, 1507, 1469, 1509,
     1486, 1497, 1470, 1487]
  , [     1521, 1471, 1511, 1500, 1499, 1515, 1501, 1517, 1597, 1525, 1502, 1518,
     1529, 1503, 1519, 1599, 1527, 1628, 1532, 1531, 1629, 1533, 1697, 1653,
     1630, 1534, 1657, 1631, 1535, 1699, 1655, 1701, 1660, 1659, 1686, 1661,
     1713, 1687, 1703, 1662, 1691, 1707, 1663, 1709]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 300,
    maskSum lsU (getMask i) = i + 129 := by decide

theorem M_ok : ∀ i ∈ Finset.range 300,
    maskSum lsU (getMask i) = i + 129 := by
  intro i hi
  have hi' : i < 300 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 129 ≤ n → n ≤ 428 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 129), ?_⟩
  have h := M_ok (n - 129) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 129 ≤ n → n + 129 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 129 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 129 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (129 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121415
