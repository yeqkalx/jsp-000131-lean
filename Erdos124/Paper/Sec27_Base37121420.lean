import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 14, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 14, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `251` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·156 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121420

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 14, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 156

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (14, 1),
   (20, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (14, 1),
   (20, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (14, 2), (3, 5), (7, 3), (20, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (14, 3), (3, 8),
   (20, 3), (7, 5), (3, 9), (12, 4), (14, 4),
   (3, 10), (7, 6), (20, 4), (3, 11), (12, 5),
   (3, 12), (14, 5), (7, 7), (3, 13), (12, 6),
   (20, 5), (3, 14), (7, 8), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 406 + 156 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     366, 377, 374, 367, 406, 375, 421, 380, 379, 412, 381, 433,
     413, 423, 382, 428, 414, 383, 429, 415, 437, 480, 430, 441,
     438, 431, 541, 439, 482, 444, 443, 470, 445, 485, 471, 496,
     446, 475, 497, 447, 487, 567, 492, 478, 500, 493, 479, 501,
     599, 494, 505, 502, 495, 575, 503, 1033, 508, 507, 628, 509,
     607, 629, 1035, 510]
  , [     633, 630, 511, 662, 631, 677, 636, 635, 668, 637, 689, 669,
     679, 638, 684, 670, 639, 685, 671, 693, 736, 686, 697, 694,
     687, 800, 695, 738, 700, 699, 726, 701, 741, 727, 752, 702,
     731, 753, 703, 743, 796, 748, 734, 756, 749, 735, 757, 798,
     750, 761, 758, 751, 864, 759, 825, 764, 763, 897, 765, 866,
     828, 827, 766, 829]
  , [     869, 767, 880, 830, 859, 881, 831, 871, 1248, 876, 862, 884,
     877, 863, 885, 1250, 878, 889, 886, 879, 918, 887, 933, 892,
     891, 924, 893, 945, 925, 935, 894, 940, 926, 895, 941, 927,
     949, 992, 942, 953, 950, 943, 1337, 951, 994, 956, 955, 982,
     957, 997, 983, 1008, 958, 987, 1009, 959, 999, 1393, 1004, 990,
     1012, 1005, 991, 1013]
  , [     1389, 1006, 1017, 1014, 1007, 1401, 1015, 1391, 1020, 1019, 1445, 1021,
     1403, 1436, 1405, 1022, 1437, 1447, 1023, 1452, 1438, 1407, 1453, 1439,
     1461, 1504, 1454, 1465, 1462, 1455, 1565, 1463, 1506, 1468, 1467, 1494,
     1469, 1509, 1495, 1520, 1470, 1499, 1521, 1471, 1511, 1591, 1516, 1502,
     1524, 1517, 1503, 1525, 1623, 1518, 1529, 1526, 1519, 1599, 1527]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 251,
    maskSum lsU (getMask i) = i + 156 := by decide

theorem M_ok : ∀ i ∈ Finset.range 251,
    maskSum lsU (getMask i) = i + 156 := by
  intro i hi
  have hi' : i < 251 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 156 ≤ n → n ≤ 406 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 156), ?_⟩
  have h := M_ok (n - 156) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 156 ≤ n → n + 156 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 156 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 156 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (156 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121420
