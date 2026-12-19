import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 8, 9, 10, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 8, 9, 10, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `224` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·72 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4891011

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 8, 9, 10, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 72

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (9, 1), (10, 1), (11, 1),
   (4, 2), (4, 3), (8, 2), (9, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (9, 1), (10, 1), (11, 1),
   (4, 2), (4, 3), (8, 2), (9, 2), (10, 2),
   (11, 2), (4, 4), (8, 3), (9, 3), (10, 3),
   (4, 5), (11, 3), (4, 6), (8, 4), (9, 4),
   (10, 4), (11, 4), (4, 7), (8, 5), (9, 5),
   (4, 8), (10, 5), (11, 5), (4, 9), (8, 6),
   (9, 6), (10, 6), (4, 10), (11, 6), (8, 7),
   (4, 11), (9, 7), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 295 + 72 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     66, 68, 72, 80, 67, 69, 73, 81, 96, 70, 74, 76,
     84, 71, 75, 77, 85, 89, 104, 78, 86, 90, 92, 79,
     87, 91, 93, 108, 116, 103, 94, 109, 117, 121, 95, 110,
     118, 122, 124, 111, 119, 123, 125, 285, 300, 308, 126, 286,
     301, 309, 127, 287, 302, 310, 314, 316, 192, 311, 315, 317,
     193, 539, 541, 318]
  , [     194, 196, 200, 208, 195, 197, 201, 209, 224, 198, 202, 204,
     212, 199, 203, 205, 213, 217, 232, 206, 214, 218, 220, 207,
     215, 219, 221, 236, 244, 231, 222, 237, 245, 249, 223, 238,
     246, 250, 252, 239, 247, 251, 253, 349, 364, 372, 254, 350,
     365, 373, 255, 351, 366, 374, 378, 380, 367, 375, 379, 381,
     599, 603, 605, 382]
  , [     628, 615, 606, 383, 629, 633, 607, 622, 630, 448, 636, 623,
     631, 449, 637, 797, 812, 450, 452, 456, 464, 451, 453, 457,
     465, 480, 454, 458, 460, 468, 455, 459, 461, 469, 473, 488,
     462, 470, 474, 476, 463, 471, 475, 477, 492, 500, 487, 478,
     493, 501, 505, 479, 494, 502, 506, 508, 495, 503, 507, 509,
     727, 731, 733, 510]
  , [     756, 743, 734, 511, 757, 761, 735, 750, 758, 762, 764, 751,
     759, 763, 765, 861, 876, 884, 766, 862, 877, 885, 767, 863,
     878, 886, 890, 892, 879, 887, 891, 893]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 224,
    maskSum lsU (getMask i) = i + 72 := by decide

theorem M_ok : ∀ i ∈ Finset.range 224,
    maskSum lsU (getMask i) = i + 72 := by
  intro i hi
  have hi' : i < 224 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 72 ≤ n → n ≤ 295 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 72), ?_⟩
  have h := M_ok (n - 72) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 72 ≤ n → n + 72 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 72 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 72 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (72 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4891011
