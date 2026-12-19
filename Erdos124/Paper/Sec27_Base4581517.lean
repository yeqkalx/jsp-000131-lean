import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 15, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 15, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `181` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·19 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581517

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 15, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 19

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (15, 2), (4, 4), (17, 2), (8, 3), (5, 4),
   (4, 5), (5, 5), (15, 3), (4, 6), (8, 4),
   (17, 3), (5, 6), (4, 7), (8, 5), (15, 4),
   (4, 8), (5, 7), (17, 4), (4, 9), (8, 6),
   (5, 8), (15, 5), (4, 10), (17, 5), (5, 9),
   (8, 7), (4, 11), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 199 + 19 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     9, 10, 18, 34, 12, 11, 19, 35, 13, 14, 22, 38,
     24, 15, 23, 39, 25, 26, 42, 50, 28, 27, 43, 51,
     29, 30, 46, 54, 98, 31, 47, 55, 99, 57, 58, 86,
     102, 60, 59, 87, 103, 61, 62, 106, 114, 92, 63, 107,
     115, 93, 94, 110, 118, 132, 95, 111, 119, 133, 121, 122,
     136, 144, 124, 123]
  , [     137, 138, 125, 126, 140, 139, 147, 127, 141, 142, 150, 166,
     152, 143, 151, 167, 153, 154, 170, 178, 156, 155, 171, 179,
     157, 158, 174, 182, 226, 159, 175, 183, 227, 185, 186, 214,
     230, 188, 187, 215, 231, 189, 190, 234, 242, 220, 191, 235,
     243, 221, 222, 238, 246, 388, 223, 239, 247, 389, 249, 250,
     392, 400, 252, 251]
  , [     393, 394, 253, 254, 396, 395, 403, 255, 397, 398, 406, 422,
     408, 399, 407, 423, 409, 410, 426, 434, 412, 411, 427, 435,
     413, 414, 430, 438, 482, 415, 431, 439, 483, 441, 442, 470,
     486, 444, 443, 471, 487, 445, 446, 490, 498, 476, 447, 491,
     499, 477, 478, 494, 502]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 181,
    maskSum lsU (getMask i) = i + 19 := by decide

theorem M_ok : ∀ i ∈ Finset.range 181,
    maskSum lsU (getMask i) = i + 19 := by
  intro i hi
  have hi' : i < 181 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 19 ≤ n → n ≤ 199 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 19), ?_⟩
  have h := M_ok (n - 19) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 19 ≤ n → n + 19 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 19 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 19 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (19 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581517
