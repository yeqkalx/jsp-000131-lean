import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `185` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·16 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 16

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (14, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (14, 2), (4, 4), (16, 2), (8, 3), (5, 4),
   (4, 5), (14, 3), (5, 5), (4, 6), (8, 4),
   (16, 3), (5, 6), (4, 7), (8, 5), (14, 4),
   (4, 8), (16, 4), (5, 7), (4, 9), (8, 6),
   (5, 8), (14, 5), (4, 10), (16, 5), (5, 9),
   (8, 7), (4, 11), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 200 + 16 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     16, 7, 9, 10, 17, 18, 12, 11, 20, 19, 13, 14,
     21, 22, 24, 15, 48, 23, 25, 26, 49, 50, 28, 27,
     52, 51, 29, 30, 53, 54, 56, 31, 75, 55, 57, 58,
     78, 85, 60, 59, 79, 112, 61, 62, 90, 113, 114, 63,
     91, 116, 115, 93, 94, 117, 118, 120, 95, 131, 119, 121,
     122, 134, 136, 124]
  , [     123, 135, 137, 125, 126, 146, 140, 139, 127, 147, 141, 142,
     149, 150, 152, 143, 176, 151, 153, 154, 177, 178, 156, 155,
     180, 179, 157, 158, 181, 182, 184, 159, 203, 183, 185, 186,
     206, 213, 188, 187, 207, 240, 189, 190, 218, 241, 242, 191,
     219, 244, 243, 221, 222, 245, 246, 248, 223, 387, 247, 249,
     250, 390, 392, 252]
  , [     251, 391, 393, 253, 254, 402, 396, 395, 255, 403, 397, 398,
     405, 406, 408, 399, 432, 407, 409, 410, 433, 434, 412, 411,
     436, 435, 413, 414, 437, 438, 440, 415, 459, 439, 441, 442,
     462, 469, 444, 443, 463, 496, 445, 446, 474, 497, 498, 447,
     475, 500, 499, 477, 478, 501, 502, 504, 479]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 185,
    maskSum lsU (getMask i) = i + 16 := by decide

theorem M_ok : ∀ i ∈ Finset.range 185,
    maskSum lsU (getMask i) = i + 16 := by
  intro i hi
  have hi' : i < 185 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 16 ≤ n → n ≤ 200 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 16), ?_⟩
  have h := M_ok (n - 16) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 16 ≤ n → n + 16 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 16 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 16 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (16 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581416
