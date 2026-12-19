import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `255` entries for the `10` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·111 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 111

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (13, 1), (19, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (13, 1), (19, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (13, 2),
   (3, 5), (19, 2), (5, 4), (3, 6), (3, 7),
   (13, 3), (5, 5), (3, 8), (19, 3), (5, 6),
   (3, 9), (13, 4), (3, 10), (5, 7), (19, 4),
   (3, 11), (13, 5), (5, 8), (3, 12), (3, 13),
   (5, 9), (19, 5), (3, 14), (13, 6), (5, 10),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 365 + 111 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 149, 152, 150, 164, 153, 151, 154, 168, 166, 155, 156,
     167, 170, 157, 202, 158, 172, 203, 159, 173, 210, 174, 180,
     206, 175, 181, 184, 182, 216, 185, 183, 186, 215, 218, 187,
     188, 219, 220, 189, 234, 190, 276, 222, 191, 277, 223, 237,
     292, 238, 244, 282, 239, 245, 248, 246, 295, 249, 247, 250,
     286, 300, 251, 252]
  , [     301, 338, 253, 308, 254, 303, 309, 255, 310, 344, 313, 311,
     314, 343, 346, 315, 316, 347, 348, 317, 362, 318, 532, 350,
     319, 533, 351, 365, 548, 366, 372, 384, 367, 373, 376, 374,
     386, 377, 375, 378, 388, 556, 379, 380, 392, 390, 381, 393,
     382, 394, 400, 383, 395, 396, 569, 402, 397, 599, 398, 404,
     572, 399, 405, 408]
  , [     406, 420, 409, 407, 410, 424, 422, 411, 412, 423, 426, 413,
     458, 414, 428, 459, 415, 429, 466, 430, 436, 462, 431, 437,
     440, 438, 472, 441, 439, 442, 471, 474, 443, 444, 475, 476,
     445, 490, 446, 660, 478, 447, 661, 479, 493, 676, 494, 500,
     666, 495, 501, 504, 502, 679, 505, 503, 506, 670, 684, 507,
     508, 685, 722, 509]
  , [     692, 510, 687, 693, 511, 694, 728, 697, 695, 698, 727, 730,
     699, 700, 731, 732, 701, 746, 702, 788, 734, 703, 789, 735,
     749, 804, 750, 756, 794, 751, 757, 760, 758, 807, 761, 759,
     762, 798, 812, 763, 764, 813, 850, 765, 820, 766, 815, 821,
     767, 822, 856, 825, 823, 826, 855, 858, 827, 828, 859, 860,
     829, 874, 830]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 255,
    maskSum lsU (getMask i) = i + 111 := by decide

theorem M_ok : ∀ i ∈ Finset.range 255,
    maskSum lsU (getMask i) = i + 111 := by
  intro i hi
  have hi' : i < 255 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 111 ≤ n → n ≤ 365 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 111), ?_⟩
  have h := M_ok (n - 111) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 111 ≤ n → n + 111 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 111 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 111 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (111 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351319
