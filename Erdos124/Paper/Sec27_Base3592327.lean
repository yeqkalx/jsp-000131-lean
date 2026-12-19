import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 9, 23, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 9, 23, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `195` entries for the `10` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·48 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3592327

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 9, 23, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 48

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (23, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (23, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (9, 2),
   (5, 3), (3, 5), (23, 2), (5, 4), (3, 6),
   (9, 3), (27, 2), (3, 7), (5, 5), (3, 8),
   (9, 4), (23, 3), (5, 6), (3, 9), (27, 3),
   (3, 10), (9, 5), (5, 7), (3, 11), (23, 4),
   (5, 8), (3, 12), (9, 6), (27, 4), (3, 13),
   (5, 9), (3, 14), (9, 7), (23, 5), (5, 10),
   (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 242 + 48 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     46, 31, 78, 47, 96, 50, 192, 82, 51, 52, 83, 84,
     53, 100, 54, 196, 86, 55, 60, 87, 92, 61, 108, 62,
     204, 94, 63, 110, 95, 206, 111, 224, 114, 256, 210, 115,
     116, 211, 212, 117, 228, 118, 260, 214, 119, 124, 215, 220,
     125, 236, 126, 268, 222, 127, 238, 223, 270, 239, 288, 242,
     320, 274, 243, 244]
  , [     275, 276, 245, 292, 246, 324, 278, 247, 252, 279, 284, 253,
     300, 254, 332, 286, 255, 302, 287, 334, 303, 352, 306, 448,
     338, 307, 308, 339, 340, 309, 356, 310, 452, 342, 311, 316,
     343, 348, 317, 364, 318, 460, 350, 319, 366, 351, 462, 367,
     480, 370, 768, 466, 371, 372, 467, 468, 373, 484, 374, 772,
     470, 375, 380, 471]
  , [     476, 381, 492, 382, 780, 478, 383, 494, 479, 782, 495, 800,
     498, 832, 786, 499, 500, 787, 788, 501, 804, 502, 836, 790,
     503, 508, 791, 796, 509, 812, 510, 844, 798, 511, 814, 799,
     846, 815, 864, 818, 960, 850, 819, 820, 851, 852, 821, 868,
     822, 964, 854, 823, 828, 855, 860, 829, 876, 830, 972, 862,
     831, 878, 863, 974]
  , [     879, 992, 882]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 195,
    maskSum lsU (getMask i) = i + 48 := by decide

theorem M_ok : ∀ i ∈ Finset.range 195,
    maskSum lsU (getMask i) = i + 48 := by
  intro i hi
  have hi' : i < 195 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 48 ≤ n → n ≤ 242 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 48), ?_⟩
  have h := M_ok (n - 48) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 48 ≤ n → n + 48 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 48 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 48 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (48 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3592327
