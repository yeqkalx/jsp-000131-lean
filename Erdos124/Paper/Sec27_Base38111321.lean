import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 13, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 13, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `193` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111321

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 13, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5), (21, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (21, 3), (11, 4), (3, 9), (13, 4), (8, 5),
   (3, 10), (11, 5), (3, 11), (21, 4), (8, 6),
   (13, 5), (3, 12), (3, 13), (11, 6), (8, 7),
   (21, 5), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 275 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     123, 125, 146, 139, 141, 147, 126, 260, 153, 127, 162, 150,
     143, 154, 151, 176, 155, 157, 177, 166, 197, 170, 158, 178,
     171, 159, 179, 181, 199, 185, 174, 205, 182, 175, 186, 183,
     206, 187, 189, 207, 218, 215, 240, 190, 221, 241, 191, 302,
     234, 222, 242, 235, 223, 243, 245, 317, 249, 238, 343, 246,
     239, 250, 247, 319]
  , [     251, 253, 350, 370, 363, 351, 254, 373, 560, 255, 366, 400,
     374, 367, 378, 375, 562, 379, 381, 402, 395, 397, 403, 382,
     589, 409, 383, 418, 406, 399, 410, 407, 432, 411, 413, 433,
     422, 453, 426, 414, 434, 427, 415, 435, 437, 455, 441, 430,
     461, 438, 431, 442, 439, 462, 443, 445, 463, 474, 471, 496,
     446, 477, 497, 447]
  , [     772, 490, 478, 498, 491, 479, 499, 501, 688, 505, 494, 689,
     502, 495, 506, 503, 690, 507, 509, 691, 693, 711, 697, 510,
     717, 694, 511, 698, 695, 718, 699, 701, 719, 730, 727, 752,
     702, 733, 753, 703, 814, 746, 734, 754, 747, 735, 755, 757,
     829, 761, 750, 855, 758, 751, 762, 759, 831, 763, 765, 862,
     882, 875, 863, 766]
  , [     885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 193,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 193,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 193 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 275 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111321
