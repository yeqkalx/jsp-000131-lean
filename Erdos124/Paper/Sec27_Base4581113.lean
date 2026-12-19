import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 11, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 11, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `181` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·15 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581113

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 11, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 15

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (11, 2),
   (5, 3), (13, 2), (4, 4), (8, 3), (5, 4),
   (4, 5), (11, 3), (13, 3), (5, 5), (4, 6),
   (8, 4), (11, 4), (5, 6), (4, 7), (13, 4),
   (8, 5), (4, 8), (5, 7), (11, 5), (4, 9),
   (8, 6), (13, 5), (5, 8), (4, 10), (11, 6),
   (5, 9), (8, 7), (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 195 + 15 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     9, 10, 7, 18, 12, 11, 20, 19, 13, 14, 21, 22,
     40, 15, 26, 23, 41, 28, 27, 50, 44, 29, 30, 51,
     45, 46, 31, 54, 82, 47, 58, 55, 83, 60, 59, 85,
     86, 61, 62, 90, 87, 105, 63, 91, 114, 108, 93, 94,
     115, 109, 110, 95, 118, 129, 111, 122, 119, 132, 124, 123,
     136, 133, 125, 126]
  , [     137, 138, 135, 127, 140, 139, 148, 147, 141, 142, 149, 150,
     168, 143, 154, 151, 169, 156, 155, 178, 172, 157, 158, 179,
     173, 174, 159, 182, 210, 175, 186, 183, 211, 188, 187, 213,
     214, 189, 190, 218, 215, 233, 191, 219, 242, 236, 221, 222,
     243, 237, 238, 223, 246, 385, 239, 250, 247, 388, 252, 251,
     392, 389, 253, 254]
  , [     393, 394, 391, 255, 396, 395, 404, 403, 397, 398, 405, 406,
     424, 399, 410, 407, 425, 412, 411, 434, 428, 413, 414, 435,
     429, 430, 415, 438, 466, 431, 442, 439, 467, 444, 443, 469,
     470, 445, 446, 474, 471, 489, 447, 475, 498, 492, 477, 478,
     499, 493, 494, 479, 502]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 181,
    maskSum lsU (getMask i) = i + 15 := by decide

theorem M_ok : ∀ i ∈ Finset.range 181,
    maskSum lsU (getMask i) = i + 15 := by
  intro i hi
  have hi' : i < 181 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 15 ≤ n → n ≤ 195 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 15), ?_⟩
  have h := M_ok (n - 15) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 15 ≤ n → n + 15 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 15 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 15 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (15 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581113
