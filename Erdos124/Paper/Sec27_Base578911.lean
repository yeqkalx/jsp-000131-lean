import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 7, 8, 9, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 7, 8, 9, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `140` entries for the `9` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·60 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base578911

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 7, 8, 9, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 60

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (7, 1), (8, 1), (9, 1), (11, 1),
   (5, 2), (7, 2), (8, 2), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (7, 1), (8, 1), (9, 1), (11, 1),
   (5, 2), (7, 2), (8, 2), (9, 2), (11, 2),
   (5, 3), (7, 3), (8, 3), (5, 4), (9, 3),
   (11, 3), (7, 4), (5, 5), (8, 4), (9, 4),
   (11, 4), (5, 6), (7, 5), (8, 5), (9, 5),
   (5, 7), (7, 6), (11, 5), (8, 6), (5, 8),
   (9, 6), (7, 7), (11, 6), (5, 9), (8, 7),
   (9, 7), (7, 8), (5, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 199 + 60 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     62, 67, 69, 73, 70, 63, 76, 82, 84, 71, 75, 77,
     83, 78, 89, 86, 90, 92, 79, 97, 87, 91, 93, 104,
     94, 112, 99, 101, 105, 95, 106, 108, 114, 116, 103, 107,
     109, 115, 110, 121, 118, 122, 124, 111, 159, 119, 123, 125,
     180, 126, 171, 173, 179, 174, 127, 182, 186, 188, 175, 293,
     183, 187, 189, 300]
  , [     190, 195, 197, 201, 198, 191, 204, 210, 212, 199, 203, 205,
     211, 206, 217, 214, 218, 220, 207, 225, 215, 219, 221, 232,
     222, 240, 227, 229, 233, 223, 234, 236, 242, 244, 231, 235,
     237, 243, 238, 249, 246, 250, 252, 239, 357, 247, 251, 253,
     364, 254, 372, 359, 363, 365, 255, 366, 377, 374, 378, 380,
     367, 415, 375, 379]
  , [     381, 436, 382, 427, 429, 435, 430, 383, 438, 442, 444, 431]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 140,
    maskSum lsU (getMask i) = i + 60 := by decide

theorem M_ok : ∀ i ∈ Finset.range 140,
    maskSum lsU (getMask i) = i + 60 := by
  intro i hi
  have hi' : i < 140 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 60 ≤ n → n ≤ 199 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 60), ?_⟩
  have h := M_ok (n - 60) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 60 ≤ n → n + 60 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 60 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 60 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (60 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base578911
