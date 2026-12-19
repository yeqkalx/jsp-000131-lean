import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 12, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 12, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `163` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·104 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111216

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 12, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 104

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (12, 2), (3, 5), (16, 2), (3, 6), (9, 3),
   (11, 3), (12, 3), (3, 7), (16, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (12, 4), (3, 10),
   (9, 5), (16, 4), (11, 5), (3, 11), (12, 5),
   (3, 12), (9, 6), (16, 5), (3, 13), (11, 6),
   (12, 6), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 266 + 104 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 147, 162, 153, 168, 163, 142, 150, 177, 143, 151, 166,
     155, 170, 167, 200, 171, 179, 158, 185, 224, 159, 174, 182,
     202, 175, 183, 203, 187, 226, 217, 232, 227, 206, 190, 241,
     207, 191, 230, 219, 234, 231, 546, 235, 243, 222, 249, 534,
     223, 238, 246, 550, 239, 247, 551, 251, 555, 563, 384, 569,
     608, 254, 558, 566]
  , [     255, 559, 567, 386, 571, 392, 387, 616, 393, 401, 416, 625,
     390, 417, 394, 391, 618, 395, 403, 418, 409, 424, 419, 398,
     406, 433, 399, 407, 422, 411, 426, 423, 456, 427, 435, 414,
     441, 480, 415, 430, 438, 458, 431, 439, 459, 443, 482, 473,
     488, 483, 462, 446, 497, 463, 447, 486, 475, 490, 487, 674,
     491, 499, 478, 505]
  , [     662, 479, 494, 502, 678, 495, 503, 679, 507, 683, 691, 670,
     697, 736, 510, 686, 694, 511, 687, 695, 715, 699, 738, 729,
     744, 739, 718, 702, 753, 719, 703, 742, 731, 746, 743]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 163,
    maskSum lsU (getMask i) = i + 104 := by decide

theorem M_ok : ∀ i ∈ Finset.range 163,
    maskSum lsU (getMask i) = i + 104 := by
  intro i hi
  have hi' : i < 163 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 104 ≤ n → n ≤ 266 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 104), ?_⟩
  have h := M_ok (n - 104) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 104 ≤ n → n + 104 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 104 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 104 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (104 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111216
