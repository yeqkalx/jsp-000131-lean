import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 11, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 11, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `156` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·91 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581119

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 11, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 91

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (11, 2),
   (5, 3), (4, 4), (19, 2), (8, 3), (5, 4),
   (4, 5), (11, 3), (5, 5), (4, 6), (8, 4),
   (19, 3), (11, 4), (5, 6), (4, 7), (8, 5),
   (4, 8), (5, 7), (19, 4), (11, 5), (4, 9),
   (8, 6), (5, 8), (4, 10), (11, 6), (5, 9),
   (8, 7), (19, 5), (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 246 + 91 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     152, 143, 150, 168, 153, 154, 151, 169, 156, 155, 197, 172,
     157, 158, 202, 173, 174, 159, 203, 184, 175, 182, 206, 185,
     186, 183, 207, 188, 187, 217, 218, 189, 190, 220, 219, 514,
     191, 221, 222, 515, 237, 238, 223, 518, 248, 239, 246, 519,
     249, 250, 247, 530, 252, 251, 391, 531, 253, 254, 402, 534,
     397, 255, 403, 535]
  , [     408, 399, 406, 424, 409, 410, 407, 425, 412, 411, 453, 428,
     413, 414, 458, 429, 430, 415, 459, 440, 431, 438, 462, 441,
     442, 439, 463, 444, 443, 473, 474, 445, 446, 476, 475, 607,
     447, 477, 478, 630, 493, 494, 479, 631, 504, 495, 502, 647,
     505, 506, 503, 658, 508, 507, 639, 659, 509, 510, 655, 662,
     680, 511, 666, 663]
  , [     681, 668, 667, 709, 684, 669, 670, 714, 685, 686, 671, 715,
     696, 687, 694, 718, 697, 698, 695, 719, 700, 699, 729, 730,
     701, 702, 732, 731]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 156,
    maskSum lsU (getMask i) = i + 91 := by decide

theorem M_ok : ∀ i ∈ Finset.range 156,
    maskSum lsU (getMask i) = i + 91 := by
  intro i hi
  have hi' : i < 156 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 91 ≤ n → n ≤ 246 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 91), ?_⟩
  have h := M_ok (n - 91) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 91 ≤ n → n + 91 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 91 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 91 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (91 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581119
