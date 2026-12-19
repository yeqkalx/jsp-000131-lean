import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 12, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 12, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `185` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·115 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310121315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 12, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 115

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (10, 2), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (13, 2), (15, 2), (3, 5), (3, 6), (10, 3),
   (12, 3), (3, 7), (13, 3), (15, 3), (3, 8),
   (10, 4), (3, 9), (12, 4), (13, 4), (15, 4),
   (3, 10), (10, 5), (3, 11), (12, 5), (13, 5),
   (3, 12), (15, 5), (10, 6), (3, 13), (12, 6),
   (3, 14), (13, 6), (10, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 299 + 115 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 151, 170, 155, 157, 171, 173, 181, 201, 185, 158, 225,
     174, 159, 202, 175, 183, 203, 187, 189, 227, 217, 283, 233,
     206, 190, 309, 207, 191, 234, 219, 221, 235, 237, 245, 311,
     249, 222, 317, 238, 223, 515, 239, 247, 318, 251, 253, 319,
     362, 347, 349, 363, 254, 373, 525, 255, 350, 537, 366, 351,
     526, 367, 375, 527]
  , [     379, 381, 384, 541, 555, 385, 565, 382, 569, 542, 383, 386,
     388, 586, 387, 389, 587, 393, 401, 611, 417, 390, 617, 394,
     391, 404, 395, 397, 405, 419, 409, 619, 425, 398, 406, 633,
     399, 407, 426, 411, 413, 427, 429, 437, 457, 441, 414, 481,
     430, 415, 458, 431, 439, 459, 443, 445, 483, 473, 643, 489,
     462, 446, 657, 463]
  , [     447, 490, 475, 477, 491, 493, 501, 653, 505, 478, 665, 494,
     479, 654, 495, 503, 655, 507, 509, 667, 669, 683, 685, 693,
     510, 697, 670, 511, 686, 671, 714, 687, 695, 715, 699, 701,
     739, 729, 795, 745, 718, 702, 821, 719, 703, 746, 731, 733,
     747, 749, 757, 823, 761, 734, 829, 750, 735]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 185,
    maskSum lsU (getMask i) = i + 115 := by decide

theorem M_ok : ∀ i ∈ Finset.range 185,
    maskSum lsU (getMask i) = i + 115 := by
  intro i hi
  have hi' : i < 185 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 115 ≤ n → n ≤ 299 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 115), ?_⟩
  have h := M_ok (n - 115) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 115 ≤ n → n + 115 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 115 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 115 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (115 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310121315
