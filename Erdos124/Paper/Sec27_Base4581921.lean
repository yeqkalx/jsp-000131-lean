import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 19, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 19, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `181` entries for the `9` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·23 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 19, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 23

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (4, 2), (19, 1),
   (21, 1), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (4, 2), (19, 1),
   (21, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (4, 4), (19, 2), (21, 2), (8, 3), (5, 4),
   (4, 5), (5, 5), (4, 6), (8, 4), (19, 3),
   (21, 3), (5, 6), (4, 7), (8, 5), (4, 8),
   (5, 7), (19, 4), (21, 4), (4, 9), (8, 6),
   (5, 8), (4, 10), (5, 9), (8, 7), (19, 5),
   (21, 5), (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 203 + 23 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     17, 12, 11, 34, 20, 13, 14, 35, 21, 22, 15, 38,
     24, 23, 40, 39, 25, 26, 41, 42, 28, 27, 44, 43,
     29, 30, 45, 46, 98, 31, 54, 47, 99, 56, 55, 79,
     102, 57, 58, 104, 103, 60, 59, 105, 106, 61, 62, 108,
     107, 93, 63, 109, 110, 133, 95, 118, 111, 136, 120, 119,
     144, 137, 121, 122]
  , [     145, 140, 124, 123, 148, 141, 125, 126, 149, 150, 143, 127,
     152, 151, 168, 167, 153, 154, 169, 170, 156, 155, 172, 171,
     157, 158, 173, 174, 226, 159, 182, 175, 227, 184, 183, 207,
     230, 185, 186, 232, 231, 188, 187, 233, 234, 189, 190, 236,
     235, 221, 191, 237, 238, 389, 223, 246, 239, 392, 248, 247,
     400, 393, 249, 250]
  , [     401, 396, 252, 251, 404, 397, 253, 254, 405, 406, 399, 255,
     408, 407, 424, 423, 409, 410, 425, 426, 412, 411, 428, 427,
     413, 414, 429, 430, 482, 415, 438, 431, 483, 440, 439, 463,
     486, 441, 442, 488, 487, 444, 443, 489, 490, 445, 446, 492,
     491, 477, 447, 493, 494]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 181,
    maskSum lsU (getMask i) = i + 23 := by decide

theorem M_ok : ∀ i ∈ Finset.range 181,
    maskSum lsU (getMask i) = i + 23 := by
  intro i hi
  have hi' : i < 181 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 23 ≤ n → n ≤ 203 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 23), ?_⟩
  have h := M_ok (n - 23) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 23 ≤ n → n + 23 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 23 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 23 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (23 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581921
