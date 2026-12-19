import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `171` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·101 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111317

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 101

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (3, 5), (17, 2), (3, 6), (9, 3),
   (11, 3), (3, 7), (13, 3), (17, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (13, 4), (3, 10),
   (9, 5), (17, 4), (11, 5), (3, 11), (13, 5),
   (3, 12), (9, 6), (17, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 101 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     138, 135, 146, 139, 152, 147, 162, 153, 168, 142, 176, 150,
     143, 154, 151, 166, 155, 170, 167, 178, 171, 184, 158, 209,
     185, 159, 174, 202, 182, 175, 186, 183, 211, 187, 217, 232,
     206, 240, 214, 190, 218, 215, 191, 219, 234, 231, 242, 235,
     248, 222, 560, 249, 223, 238, 535, 246, 239, 250, 247, 562,
     251, 384, 542, 593]
  , [     385, 543, 254, 586, 566, 255, 386, 567, 392, 387, 400, 393,
     590, 401, 416, 390, 602, 394, 391, 402, 395, 408, 403, 418,
     409, 424, 398, 432, 406, 399, 410, 407, 422, 411, 426, 423,
     434, 427, 440, 414, 465, 441, 415, 430, 458, 438, 431, 442,
     439, 467, 443, 473, 488, 462, 496, 470, 446, 474, 471, 447,
     475, 490, 487, 498]
  , [     491, 504, 478, 688, 505, 479, 494, 663, 502, 495, 506, 503,
     690, 507, 696, 670, 721, 697, 671, 510, 714, 694, 511, 698,
     695, 723, 699, 729, 744, 718, 752, 726, 702, 730, 727, 703,
     731, 746, 743, 754, 747, 760, 734]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 171,
    maskSum lsU (getMask i) = i + 101 := by decide

theorem M_ok : ∀ i ∈ Finset.range 171,
    maskSum lsU (getMask i) = i + 101 := by
  intro i hi
  have hi' : i < 171 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 101 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 101), ?_⟩
  have h := M_ok (n - 101) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 101 ≤ n → n + 101 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 101 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 101 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (101 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111317
