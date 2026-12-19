import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 13, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 13, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `253` entries for the `10` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·113 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351321

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 13, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 113

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (13, 1), (21, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (13, 1), (21, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (13, 2),
   (3, 5), (21, 2), (5, 4), (3, 6), (3, 7),
   (13, 3), (5, 5), (3, 8), (21, 3), (5, 6),
   (3, 9), (13, 4), (3, 10), (5, 7), (3, 11),
   (21, 4), (13, 5), (5, 8), (3, 12), (3, 13),
   (5, 9), (21, 5), (3, 14), (13, 6), (5, 10),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 365 + 113 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     194, 149, 152, 150, 196, 153, 151, 154, 200, 169, 155, 156,
     199, 202, 157, 172, 158, 177, 173, 159, 174, 210, 179, 175,
     211, 207, 181, 184, 182, 216, 185, 183, 186, 215, 218, 187,
     188, 219, 220, 189, 289, 190, 236, 222, 191, 237, 223, 238,
     324, 243, 239, 282, 328, 245, 248, 246, 327, 249, 247, 250,
     286, 305, 251, 252]
  , [     302, 338, 253, 303, 254, 335, 309, 255, 310, 344, 313, 311,
     314, 343, 346, 315, 316, 347, 348, 317, 545, 318, 364, 350,
     319, 365, 351, 366, 580, 371, 367, 538, 385, 373, 376, 374,
     583, 377, 375, 378, 542, 389, 379, 380, 558, 393, 381, 394,
     382, 591, 395, 383, 566, 401, 397, 402, 398, 417, 403, 399,
     572, 450, 405, 408]
  , [     406, 452, 409, 407, 410, 456, 425, 411, 412, 455, 458, 413,
     428, 414, 433, 429, 415, 430, 466, 435, 431, 467, 463, 437,
     440, 438, 472, 441, 439, 442, 471, 474, 443, 444, 475, 476,
     445, 673, 446, 492, 478, 447, 493, 479, 494, 708, 499, 495,
     666, 712, 501, 504, 502, 711, 505, 503, 506, 670, 689, 507,
     508, 686, 722, 509]
  , [     687, 510, 719, 693, 511, 694, 728, 697, 695, 698, 727, 730,
     699, 700, 731, 732, 701, 801, 702, 748, 734, 703, 749, 735,
     750, 836, 755, 751, 794, 840, 757, 760, 758, 839, 761, 759,
     762, 798, 817, 763, 764, 814, 850, 765, 815, 766, 847, 821,
     767, 822, 856, 825, 823, 826, 855, 858, 827, 828, 859, 860,
     829]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 253,
    maskSum lsU (getMask i) = i + 113 := by decide

theorem M_ok : ∀ i ∈ Finset.range 253,
    maskSum lsU (getMask i) = i + 113 := by
  intro i hi
  have hi' : i < 253 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 113 ≤ n → n ≤ 365 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 113), ?_⟩
  have h := M_ok (n - 113) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 113 ≤ n → n + 113 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 113 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 113 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (113 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351321
