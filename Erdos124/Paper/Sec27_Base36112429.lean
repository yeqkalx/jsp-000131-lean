import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 24, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 24, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `224` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·62 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36112429

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 24, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 62

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (24, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (24, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (24, 2), (3, 6), (29, 2),
   (6, 4), (11, 3), (3, 7), (3, 8), (6, 5),
   (24, 3), (11, 4), (3, 9), (29, 3), (6, 6),
   (3, 10), (11, 5), (3, 11), (6, 7), (24, 4),
   (3, 12), (29, 4), (3, 13), (6, 8), (11, 6),
   (3, 14), (24, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 285 + 62 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     56, 53, 88, 57, 54, 89, 58, 55, 90, 59, 149, 91,
     61, 150, 93, 62, 151, 94, 63, 167, 95, 113, 257, 111,
     114, 176, 205, 115, 177, 120, 117, 178, 121, 118, 179, 122,
     119, 181, 123, 185, 182, 125, 186, 183, 126, 187, 273, 127,
     189, 274, 221, 190, 275, 222, 191, 277, 223, 241, 278, 239,
     242, 279, 329, 243]
  , [     295, 248, 245, 389, 249, 246, 304, 250, 247, 305, 251, 303,
     306, 253, 338, 307, 254, 312, 309, 255, 313, 310, 345, 314,
     311, 346, 315, 405, 347, 317, 406, 349, 318, 407, 350, 319,
     423, 351, 369, 539, 367, 370, 432, 461, 371, 433, 376, 373,
     434, 377, 374, 435, 378, 375, 437, 379, 441, 438, 381, 442,
     439, 382, 443, 570]
  , [     383, 445, 571, 477, 446, 573, 478, 447, 574, 479, 497, 575,
     495, 498, 625, 769, 499, 626, 504, 501, 627, 505, 502, 629,
     506, 503, 630, 507, 634, 631, 509, 635, 697, 510, 637, 698,
     511, 638, 699, 785, 639, 701, 786, 733, 702, 787, 734, 703,
     789, 735, 753, 790, 751, 754, 791, 841, 755, 807, 760, 757,
     901, 761, 758, 816]
  , [     762, 759, 817, 763, 815, 818, 765, 850, 819, 766, 824, 821,
     767, 825, 822, 857, 826, 823, 858, 827, 917, 859, 829, 918,
     861, 830, 919, 862, 831, 935, 863, 881]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 224,
    maskSum lsU (getMask i) = i + 62 := by decide

theorem M_ok : ∀ i ∈ Finset.range 224,
    maskSum lsU (getMask i) = i + 62 := by
  intro i hi
  have hi' : i < 224 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 62 ≤ n → n ≤ 285 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 62), ?_⟩
  have h := M_ok (n - 62) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 62 ≤ n → n + 62 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 62 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 62 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (62 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36112429
