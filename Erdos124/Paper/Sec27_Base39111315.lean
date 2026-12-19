import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `169` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·101 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 101

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (9, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (13, 2), (15, 2), (3, 5), (3, 6), (9, 3),
   (11, 3), (3, 7), (13, 3), (15, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (13, 4), (15, 4),
   (3, 10), (9, 5), (11, 5), (3, 11), (13, 5),
   (3, 12), (9, 6), (15, 5), (3, 13), (11, 6),
   (3, 14), (9, 7), (13, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 269 + 101 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     138, 135, 146, 139, 152, 147, 168, 153, 176, 142, 193, 150,
     143, 154, 151, 170, 155, 178, 171, 184, 179, 201, 158, 209,
     174, 159, 182, 175, 186, 183, 203, 187, 211, 232, 217, 240,
     206, 190, 214, 207, 191, 215, 234, 219, 242, 235, 248, 243,
     560, 222, 577, 238, 223, 246, 239, 250, 247, 562, 251, 568,
     563, 384, 542, 593]
  , [     254, 543, 566, 255, 570, 567, 386, 571, 392, 387, 400, 393,
     416, 401, 598, 390, 575, 394, 391, 402, 395, 408, 403, 424,
     409, 432, 398, 449, 406, 399, 410, 407, 426, 411, 434, 427,
     440, 435, 457, 414, 465, 430, 415, 438, 431, 442, 439, 459,
     443, 467, 488, 473, 496, 462, 446, 470, 463, 447, 471, 490,
     475, 498, 491, 504]
  , [     499, 688, 478, 705, 494, 479, 502, 495, 506, 503, 690, 507,
     696, 691, 713, 670, 721, 510, 671, 694, 511, 698, 695, 715,
     699, 723, 744, 729, 752, 718, 702, 726, 719, 703, 727, 746,
     731, 754, 747, 760, 755]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 169,
    maskSum lsU (getMask i) = i + 101 := by decide

theorem M_ok : ∀ i ∈ Finset.range 169,
    maskSum lsU (getMask i) = i + 101 := by
  intro i hi
  have hi' : i < 169 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 101 ≤ n → n ≤ 269 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 101), ?_⟩
  have h := M_ok (n - 101) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 101 ≤ n → n + 101 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 101 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 101 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (101 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111315
