import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 9, 13, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 9, 13, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `221` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·30 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3591327

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 9, 13, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 30

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (13, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (13, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (9, 2),
   (5, 3), (13, 2), (3, 5), (5, 4), (3, 6),
   (9, 3), (27, 2), (3, 7), (13, 3), (5, 5),
   (3, 8), (9, 4), (5, 6), (3, 9), (27, 3),
   (13, 4), (3, 10), (9, 5), (5, 7), (3, 11),
   (13, 5), (5, 8), (3, 12), (9, 6), (27, 4),
   (3, 13), (5, 9), (3, 14), (9, 7), (13, 6),
   (5, 10), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 250 + 30 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     23, 28, 66, 35, 29, 67, 30, 37, 48, 31, 80, 49,
     39, 44, 71, 76, 45, 52, 46, 84, 53, 47, 54, 79,
     86, 55, 60, 87, 92, 61, 99, 62, 195, 94, 63, 112,
     95, 208, 113, 103, 108, 199, 204, 109, 116, 110, 212, 117,
     111, 118, 207, 214, 119, 124, 215, 220, 125, 227, 126, 259,
     222, 127, 240, 223]
  , [     272, 241, 231, 236, 263, 268, 237, 244, 238, 276, 245, 239,
     246, 271, 278, 247, 252, 279, 284, 253, 291, 254, 323, 286,
     255, 304, 287, 336, 305, 295, 300, 327, 332, 301, 308, 302,
     340, 309, 303, 310, 335, 342, 311, 316, 343, 348, 317, 355,
     318, 451, 350, 319, 368, 351, 464, 369, 359, 364, 455, 460,
     365, 372, 366, 468]
  , [     373, 367, 374, 463, 470, 375, 380, 471, 476, 381, 483, 382,
     771, 478, 383, 496, 479, 784, 497, 487, 492, 775, 780, 493,
     500, 494, 788, 501, 495, 502, 783, 790, 503, 508, 791, 796,
     509, 803, 510, 835, 798, 511, 816, 799, 848, 817, 807, 812,
     839, 844, 813, 820, 814, 852, 821, 815, 822, 847, 854, 823,
     828, 855, 860, 829]
  , [     867, 830, 963, 862, 831, 880, 863, 976, 881, 871, 876, 967,
     972, 877, 884, 878, 980, 885, 879, 886, 975, 982, 887, 892,
     983, 988, 893, 995, 894]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 221,
    maskSum lsU (getMask i) = i + 30 := by decide

theorem M_ok : ∀ i ∈ Finset.range 221,
    maskSum lsU (getMask i) = i + 30 := by
  intro i hi
  have hi' : i < 221 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 30 ≤ n → n ≤ 250 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 30), ?_⟩
  have h := M_ok (n - 30) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 30 ≤ n → n + 30 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 30 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 30 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (30 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3591327
