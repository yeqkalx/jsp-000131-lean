import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 8, 9, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 8, 9, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `119` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·63 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base568910

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 8, 9, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 63

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (8, 1), (9, 1), (10, 1),
   (5, 2), (6, 2), (8, 2), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (8, 1), (9, 1), (10, 1),
   (5, 2), (6, 2), (8, 2), (9, 2), (10, 2),
   (5, 3), (6, 3), (8, 3), (5, 4), (9, 3),
   (10, 3), (6, 4), (5, 5), (8, 4), (9, 4),
   (6, 5), (10, 4), (5, 6), (8, 5), (6, 6),
   (9, 5), (5, 7), (10, 5), (8, 6), (6, 7),
   (5, 8), (9, 6), (10, 6), (6, 8), (5, 9),
   (8, 7), (9, 7), (5, 10), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 181 + 63 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 79, 87, 91, 98, 93, 94, 104, 112, 99, 136, 95,
     102, 106, 114, 108, 116, 103, 107, 115, 109, 110, 118, 122,
     142, 124, 111, 119, 123, 143, 125, 126, 162, 157, 158, 168,
     127, 163, 267, 159, 166, 170, 178, 172, 180, 167, 171, 179,
     173, 174, 182, 186, 202, 188, 175, 183, 187, 203, 189, 190,
     206, 214, 218, 299]
  , [     191, 207, 215, 219, 226, 221, 222, 232, 240, 227, 331, 223,
     230, 234, 242, 236, 244, 231, 235, 243, 237, 238, 246, 250,
     360, 252, 239, 247, 251, 358, 253, 254, 364, 372, 359, 363,
     255, 365, 366, 374, 378, 398, 380, 367, 375, 379, 399, 381,
     382, 418, 413, 414, 424, 383, 419]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 119,
    maskSum lsU (getMask i) = i + 63 := by decide

theorem M_ok : ∀ i ∈ Finset.range 119,
    maskSum lsU (getMask i) = i + 63 := by
  intro i hi
  have hi' : i < 119 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 63 ≤ n → n ≤ 181 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 63), ?_⟩
  have h := M_ok (n - 63) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 63 ≤ n → n + 63 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 63 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 63 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (63 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base568910
