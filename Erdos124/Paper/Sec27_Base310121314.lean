import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 12, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 12, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `210` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·102 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310121314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 12, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 102

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (10, 2), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (13, 2), (14, 2), (3, 5), (3, 6), (10, 3),
   (12, 3), (3, 7), (13, 3), (14, 3), (3, 8),
   (10, 4), (3, 9), (12, 4), (13, 4), (14, 4),
   (3, 10), (10, 5), (3, 11), (12, 5), (13, 5),
   (3, 12), (14, 5), (10, 6), (3, 13), (12, 6),
   (3, 14), (13, 6), (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 311 + 102 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     138, 135, 148, 139, 141, 149, 165, 153, 169, 177, 142, 150,
     166, 143, 151, 167, 155, 157, 173, 181, 224, 185, 209, 158,
     174, 182, 159, 175, 183, 212, 187, 189, 213, 229, 217, 233,
     241, 190, 214, 230, 191, 215, 231, 219, 221, 237, 245, 311,
     249, 315, 222, 238, 246, 223, 239, 247, 318, 251, 253, 319,
     343, 359, 347, 349]
  , [     254, 373, 523, 255, 533, 350, 366, 374, 351, 367, 375, 550,
     379, 381, 551, 384, 541, 557, 385, 382, 569, 593, 383, 558,
     386, 388, 559, 387, 389, 416, 393, 401, 417, 601, 390, 625,
     394, 391, 404, 395, 397, 405, 421, 409, 425, 433, 398, 406,
     422, 399, 407, 423, 411, 413, 429, 437, 480, 441, 465, 414,
     430, 438, 415, 431]
  , [     439, 468, 443, 445, 469, 485, 473, 489, 497, 446, 470, 486,
     447, 471, 487, 475, 477, 493, 501, 651, 505, 661, 478, 494,
     502, 479, 495, 503, 678, 507, 509, 679, 667, 669, 685, 693,
     510, 697, 721, 511, 686, 694, 671, 687, 695, 724, 699, 701,
     725, 741, 729, 745, 753, 702, 726, 742, 703, 727, 743, 731,
     733, 749, 757, 823]
  , [     761, 827, 734, 750, 758, 735, 751, 759, 830, 763, 765, 831,
     855, 871, 859, 861, 766, 885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 210,
    maskSum lsU (getMask i) = i + 102 := by decide

theorem M_ok : ∀ i ∈ Finset.range 210,
    maskSum lsU (getMask i) = i + 102 := by
  intro i hi
  have hi' : i < 210 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 102 ≤ n → n ≤ 311 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 102), ?_⟩
  have h := M_ok (n - 102) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 102 ≤ n → n + 102 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 102 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 102 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (102 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310121314
