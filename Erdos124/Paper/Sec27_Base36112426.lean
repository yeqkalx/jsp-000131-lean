import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 24, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 24, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `227` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·59 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36112426

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 24, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 59

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (24, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (24, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (24, 2), (26, 2), (3, 6),
   (6, 4), (11, 3), (3, 7), (3, 8), (6, 5),
   (24, 3), (11, 4), (26, 3), (3, 9), (6, 6),
   (3, 10), (11, 5), (3, 11), (6, 7), (24, 4),
   (26, 4), (3, 12), (3, 13), (6, 8), (11, 6),
   (3, 14), (24, 5), (6, 9), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 285 + 59 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     51, 83, 56, 53, 85, 57, 54, 86, 58, 55, 87, 59,
     91, 149, 61, 93, 150, 62, 94, 151, 63, 95, 199, 111,
     114, 257, 173, 115, 208, 120, 117, 209, 121, 118, 210, 122,
     119, 211, 123, 181, 213, 125, 182, 214, 126, 183, 215, 127,
     219, 273, 189, 221, 274, 190, 222, 275, 191, 223, 277, 239,
     242, 278, 297, 243]
  , [     279, 248, 245, 327, 249, 246, 389, 250, 247, 336, 251, 287,
     337, 253, 306, 338, 254, 307, 339, 255, 309, 341, 313, 310,
     342, 314, 311, 343, 315, 347, 405, 317, 349, 406, 318, 350,
     407, 319, 351, 455, 367, 370, 539, 429, 371, 464, 376, 373,
     465, 377, 374, 466, 378, 375, 467, 379, 437, 469, 381, 438,
     470, 382, 439, 471]
  , [     383, 475, 567, 445, 477, 603, 446, 478, 605, 447, 479, 606,
     495, 498, 607, 711, 499, 626, 504, 501, 627, 505, 502, 629,
     506, 503, 630, 507, 634, 631, 509, 635, 693, 510, 637, 694,
     511, 638, 695, 727, 639, 731, 785, 701, 733, 786, 702, 734,
     787, 703, 735, 789, 751, 754, 790, 809, 755, 791, 760, 757,
     839, 761, 758, 901]
  , [     762, 759, 848, 763, 799, 849, 765, 818, 850, 766, 819, 851,
     767, 821, 853, 825, 822, 854, 826, 823, 855, 827, 859, 917,
     829, 861, 918, 830, 862, 919, 831, 863, 967, 879, 882]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 227,
    maskSum lsU (getMask i) = i + 59 := by decide

theorem M_ok : ∀ i ∈ Finset.range 227,
    maskSum lsU (getMask i) = i + 59 := by
  intro i hi
  have hi' : i < 227 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 59 ≤ n → n ≤ 285 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 59), ?_⟩
  have h := M_ok (n - 59) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 59 ≤ n → n + 59 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 59 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 59 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (59 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36112426
