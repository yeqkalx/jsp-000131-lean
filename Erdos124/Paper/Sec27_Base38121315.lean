import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `246` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·150 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 150

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2), (15, 2), (3, 5), (8, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (15, 3), (8, 4),
   (3, 8), (3, 9), (12, 4), (13, 4), (8, 5),
   (15, 4), (3, 10), (3, 11), (12, 5), (8, 6),
   (13, 5), (3, 12), (15, 5), (3, 13), (8, 7),
   (12, 6), (3, 14), (13, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 395 + 150 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     350, 255, 366, 351, 388, 367, 375, 380, 400, 379, 381, 401,
     390, 417, 519, 382, 396, 404, 383, 397, 405, 419, 421, 409,
     398, 406, 433, 399, 407, 412, 423, 411, 413, 427, 429, 437,
     542, 414, 441, 430, 415, 559, 431, 439, 444, 459, 443, 445,
     483, 485, 473, 462, 446, 497, 463, 447, 476, 487, 475, 477,
     491, 493, 501, 606]
  , [     478, 505, 494, 479, 623, 495, 503, 508, 635, 507, 509, 646,
     673, 1137, 638, 510, 660, 639, 511, 661, 675, 677, 665, 654,
     662, 689, 655, 663, 668, 679, 667, 669, 683, 685, 693, 781,
     670, 697, 686, 671, 782, 687, 695, 700, 715, 699, 701, 739,
     741, 729, 718, 702, 753, 719, 703, 732, 743, 731, 733, 747,
     749, 757, 827, 734]
  , [     761, 750, 735, 846, 751, 759, 764, 831, 763, 765, 859, 861,
     875, 877, 766, 1215, 862, 767, 878, 863, 900, 879, 887, 892,
     912, 891, 893, 913, 902, 929, 1271, 894, 908, 916, 895, 909,
     917, 931, 933, 921, 910, 918, 945, 911, 919, 924, 935, 923,
     925, 939, 941, 949, 1425, 926, 953, 942, 927, 1420, 943, 951,
     956, 971, 955, 957]
  , [     995, 997, 985, 974, 958, 1009, 975, 959, 988, 999, 987, 989,
     1003, 1005, 1013, 1465, 990, 1017, 1006, 991, 1463, 1007, 1015, 1020,
     1469, 1019, 1021, 1497, 1486, 1470, 1521, 1022, 1471, 1500, 1023, 1499,
     1501, 1515, 1517, 1525, 1630, 1502, 1529, 1518, 1503, 1647, 1519, 1527,
     1532, 1659, 1531, 1533, 1670, 1697]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 246,
    maskSum lsU (getMask i) = i + 150 := by decide

theorem M_ok : ∀ i ∈ Finset.range 246,
    maskSum lsU (getMask i) = i + 150 := by
  intro i hi
  have hi' : i < 246 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 150 ≤ n → n ≤ 395 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base38121315
