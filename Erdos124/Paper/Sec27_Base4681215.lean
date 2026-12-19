import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 12, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 12, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `190` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·18 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681215

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 12, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 18

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (12, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (12, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (12, 2),
   (6, 3), (15, 2), (4, 4), (8, 3), (4, 5),
   (6, 4), (12, 3), (15, 3), (4, 6), (8, 4),
   (6, 5), (4, 7), (12, 4), (8, 5), (6, 6),
   (15, 4), (4, 8), (12, 5), (4, 9), (8, 6),
   (6, 7), (15, 5), (4, 10), (6, 8), (8, 7),
   (12, 6), (4, 11), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 207 + 18 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     7, 17, 12, 18, 11, 20, 13, 19, 14, 21, 37, 22,
     15, 25, 41, 23, 39, 28, 44, 27, 43, 29, 45, 30,
     46, 53, 68, 31, 47, 57, 69, 55, 70, 60, 73, 59,
     71, 61, 76, 62, 75, 84, 77, 63, 78, 85, 101, 86,
     79, 89, 105, 87, 103, 92, 108, 91, 107, 93, 109, 94,
     110, 117, 137, 95]
  , [     111, 121, 140, 119, 139, 124, 141, 123, 142, 125, 165, 126,
     143, 153, 169, 127, 167, 156, 172, 155, 171, 157, 173, 158,
     174, 181, 196, 159, 175, 185, 197, 183, 198, 188, 201, 187,
     199, 189, 204, 190, 203, 212, 205, 191, 206, 213, 229, 214,
     207, 217, 233, 215, 231, 220, 236, 219, 235, 221, 237, 222,
     238, 245, 393, 223]
  , [     239, 249, 396, 247, 395, 252, 397, 251, 398, 253, 421, 254,
     399, 409, 425, 255, 423, 412, 428, 411, 427, 413, 429, 414,
     430, 437, 452, 415, 431, 441, 453, 439, 454, 444, 457, 443,
     455, 445, 460, 446, 459, 468, 461, 447, 462, 469, 485, 470,
     463, 473, 489, 471, 487, 476, 492, 475, 491, 477, 493, 478,
     494, 501]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 190,
    maskSum lsU (getMask i) = i + 18 := by decide

theorem M_ok : ∀ i ∈ Finset.range 190,
    maskSum lsU (getMask i) = i + 18 := by
  intro i hi
  have hi' : i < 190 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 18 ≤ n → n ≤ 207 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 18), ?_⟩
  have h := M_ok (n - 18) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 18 ≤ n → n + 18 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 18 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 18 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (18 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681215
