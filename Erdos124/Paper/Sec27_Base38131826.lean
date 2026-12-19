import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 13, 18, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 13, 18, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `291` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·64 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38131826

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 13, 18, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 64

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (18, 1),
   (26, 1), (3, 3), (8, 2), (3, 4), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (18, 1),
   (26, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (3, 5), (18, 2), (8, 3), (26, 2), (3, 6),
   (3, 7), (13, 3), (8, 4), (18, 3), (3, 8),
   (26, 3), (3, 9), (13, 4), (8, 5), (3, 10),
   (18, 4), (3, 11), (8, 6), (13, 5), (26, 4),
   (3, 12), (3, 13), (18, 5), (8, 7), (3, 14),
   (13, 6), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 354 + 64 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     55, 58, 60, 92, 59, 61, 93, 112, 130, 103, 62, 94,
     133, 63, 95, 114, 116, 134, 115, 110, 120, 138, 111, 121,
     118, 141, 146, 119, 122, 124, 142, 123, 125, 143, 153, 150,
     196, 126, 151, 154, 127, 267, 155, 157, 176, 208, 167, 170,
     158, 204, 171, 159, 178, 180, 212, 179, 174, 184, 216, 175,
     185, 182, 214, 295]
  , [     183, 186, 188, 220, 187, 189, 221, 240, 307, 231, 190, 222,
     303, 191, 223, 242, 244, 311, 243, 238, 248, 315, 239, 249,
     246, 386, 359, 247, 250, 252, 319, 251, 253, 372, 390, 371,
     366, 254, 394, 367, 255, 374, 397, 402, 375, 378, 380, 398,
     379, 381, 399, 409, 406, 452, 382, 407, 410, 383, 518, 411,
     413, 432, 464, 423]
  , [     426, 414, 460, 427, 415, 434, 436, 468, 435, 430, 440, 472,
     431, 441, 438, 470, 538, 439, 442, 444, 476, 443, 445, 477,
     496, 542, 487, 446, 478, 562, 447, 479, 498, 500, 568, 499,
     494, 504, 566, 495, 505, 502, 570, 572, 503, 506, 508, 605,
     507, 509, 615, 574, 606, 645, 510, 607, 626, 511, 646, 627,
     622, 632, 650, 623]
  , [     633, 630, 653, 658, 631, 634, 636, 654, 635, 637, 655, 665,
     662, 708, 638, 663, 666, 639, 779, 667, 669, 688, 720, 679,
     682, 670, 716, 683, 671, 690, 692, 724, 691, 686, 696, 728,
     687, 697, 694, 726, 807, 695, 698, 700, 732, 699, 701, 733,
     752, 819, 743, 702, 734, 815, 703, 735, 754, 756, 823, 755,
     750, 760, 827, 751]
  , [     761, 758, 898, 871, 759, 762, 764, 831, 763, 765, 884, 902,
     883, 878, 766, 906, 879, 767, 886, 909, 914, 887, 890, 892,
     910, 891, 893, 911, 921, 918, 964, 894, 919, 922, 895]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 291,
    maskSum lsU (getMask i) = i + 64 := by decide

theorem M_ok : ∀ i ∈ Finset.range 291,
    maskSum lsU (getMask i) = i + 64 := by
  intro i hi
  have hi' : i < 291 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 64 ≤ n → n ≤ 354 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 64), ?_⟩
  have h := M_ok (n - 64) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 64 ≤ n → n + 64 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 64 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 64 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (64 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38131826
