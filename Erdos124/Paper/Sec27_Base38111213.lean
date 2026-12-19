import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `184` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (13, 1), (3, 3), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (13, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (12, 2), (13, 2), (3, 5), (8, 3), (3, 6),
   (11, 3), (12, 3), (3, 7), (13, 3), (8, 4),
   (3, 8), (11, 4), (3, 9), (12, 4), (13, 4),
   (8, 5), (3, 10), (11, 5), (3, 11), (12, 5),
   (8, 6), (13, 5), (3, 12), (3, 13), (11, 6),
   (8, 7), (12, 6), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 266 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     127, 135, 148, 139, 141, 149, 165, 153, 169, 142, 150, 166,
     143, 151, 167, 155, 157, 173, 181, 195, 185, 158, 174, 182,
     159, 175, 183, 202, 187, 189, 203, 205, 213, 229, 190, 233,
     206, 191, 230, 207, 215, 231, 219, 221, 237, 245, 317, 249,
     222, 238, 246, 223, 239, 247, 319, 251, 253, 343, 359, 347,
     349, 254, 373, 549]
  , [     255, 350, 366, 374, 351, 367, 375, 388, 379, 381, 389, 416,
     393, 401, 382, 390, 566, 383, 391, 404, 395, 397, 405, 421,
     409, 425, 398, 406, 422, 399, 407, 423, 411, 413, 429, 437,
     451, 441, 414, 430, 438, 415, 431, 439, 458, 443, 445, 459,
     461, 469, 485, 446, 489, 462, 447, 486, 463, 471, 487, 475,
     477, 493, 501, 677]
  , [     505, 478, 494, 502, 479, 495, 503, 679, 507, 509, 685, 693,
     707, 697, 510, 686, 694, 511, 687, 695, 714, 699, 701, 715,
     717, 725, 741, 702, 745, 718, 703, 742, 719, 727, 743, 731,
     733, 749, 757, 829, 761, 734, 750, 758, 735, 751, 759, 831,
     763, 765, 855, 871, 859, 861, 766, 885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 184,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 184,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 184 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 266 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111213
