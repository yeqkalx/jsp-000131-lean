import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 12, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 12, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `212` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·102 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310121415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 12, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 102

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (14, 1),
   (15, 1), (3, 3), (3, 4), (10, 2), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (14, 1),
   (15, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (14, 2), (15, 2), (3, 5), (3, 6), (10, 3),
   (12, 3), (3, 7), (14, 3), (15, 3), (3, 8),
   (10, 4), (3, 9), (12, 4), (14, 4), (15, 4),
   (3, 10), (10, 5), (3, 11), (12, 5), (3, 12),
   (14, 5), (15, 5), (10, 6), (3, 13), (12, 6),
   (3, 14), (14, 6), (10, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 313 + 102 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     138, 135, 146, 139, 141, 147, 149, 165, 153, 169, 142, 177,
     150, 143, 154, 151, 167, 155, 157, 173, 179, 181, 267, 185,
     158, 174, 293, 159, 175, 186, 183, 205, 187, 189, 229, 217,
     233, 206, 241, 190, 207, 218, 191, 231, 219, 221, 237, 243,
     245, 311, 249, 222, 238, 357, 223, 239, 250, 247, 318, 251,
     253, 319, 359, 347]
  , [     349, 365, 254, 373, 531, 255, 350, 366, 553, 351, 367, 378,
     375, 538, 379, 381, 539, 541, 385, 563, 565, 382, 569, 542,
     383, 388, 543, 387, 389, 400, 393, 571, 401, 417, 390, 617,
     394, 391, 402, 395, 397, 403, 405, 421, 409, 425, 398, 433,
     406, 399, 410, 407, 423, 411, 413, 429, 435, 437, 635, 441,
     414, 430, 641, 415]
  , [     431, 442, 439, 461, 443, 445, 485, 473, 489, 462, 497, 446,
     463, 474, 447, 487, 475, 477, 493, 499, 501, 659, 505, 478,
     494, 681, 479, 495, 506, 503, 666, 507, 509, 667, 669, 685,
     691, 693, 510, 697, 670, 511, 805, 671, 687, 698, 695, 717,
     699, 701, 741, 729, 745, 718, 753, 702, 719, 730, 703, 743,
     731, 733, 749, 755]
  , [     757, 823, 761, 734, 750, 869, 735, 751, 762, 759, 830, 763,
     765, 831, 871, 859, 861, 877, 766, 885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 212,
    maskSum lsU (getMask i) = i + 102 := by decide

theorem M_ok : ∀ i ∈ Finset.range 212,
    maskSum lsU (getMask i) = i + 102 := by
  intro i hi
  have hi' : i < 212 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 102 ≤ n → n ≤ 313 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base310121415
