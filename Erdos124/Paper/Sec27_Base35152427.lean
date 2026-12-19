import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 15, 24, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 15, 24, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `248` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·47 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35152427

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 15, 24, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 47

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (15, 1), (24, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (15, 1), (24, 1),
   (5, 2), (3, 3), (27, 1), (3, 4), (5, 3),
   (15, 2), (3, 5), (24, 2), (5, 4), (3, 6),
   (27, 2), (3, 7), (5, 5), (15, 3), (3, 8),
   (24, 3), (5, 6), (3, 9), (27, 3), (15, 4),
   (3, 10), (5, 7), (3, 11), (24, 4), (5, 8),
   (3, 12), (27, 4), (15, 5), (3, 13), (5, 9),
   (3, 14), (24, 5), (5, 10), (15, 6), (3, 15),
   (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 294 + 47 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     27, 28, 44, 75, 29, 45, 30, 46, 97, 31, 47, 52,
     79, 84, 53, 195, 54, 56, 86, 55, 57, 87, 58, 105,
     90, 59, 60, 91, 92, 61, 203, 62, 109, 94, 63, 225,
     95, 111, 116, 207, 212, 117, 259, 118, 120, 214, 119, 121,
     215, 122, 233, 218, 123, 124, 219, 220, 125, 267, 126, 237,
     222, 127, 289, 223]
  , [     239, 244, 271, 276, 245, 323, 246, 248, 278, 247, 249, 279,
     250, 297, 282, 251, 252, 283, 284, 253, 331, 254, 301, 286,
     255, 353, 287, 303, 308, 335, 340, 309, 451, 310, 312, 342,
     311, 313, 343, 314, 361, 346, 315, 316, 347, 348, 317, 459,
     318, 365, 350, 319, 481, 351, 367, 372, 463, 468, 373, 554,
     374, 376, 470, 375]
  , [     377, 471, 378, 489, 474, 379, 380, 475, 476, 381, 596, 382,
     493, 478, 383, 598, 479, 495, 500, 570, 617, 501, 571, 502,
     504, 604, 503, 505, 574, 506, 606, 575, 507, 508, 623, 628,
     509, 724, 510, 771, 630, 511, 726, 631, 633, 727, 634, 745,
     730, 635, 636, 731, 732, 637, 779, 638, 749, 734, 639, 801,
     735, 751, 756, 783]
  , [     788, 757, 835, 758, 760, 790, 759, 761, 791, 762, 809, 794,
     763, 764, 795, 796, 765, 843, 766, 813, 798, 767, 865, 799,
     815, 820, 847, 852, 821, 963, 822, 824, 854, 823, 825, 855,
     826, 873, 858, 827, 828, 859, 860, 829, 971, 830, 877, 862,
     831, 993, 863, 879, 884, 975, 980, 885]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 248,
    maskSum lsU (getMask i) = i + 47 := by decide

theorem M_ok : ∀ i ∈ Finset.range 248,
    maskSum lsU (getMask i) = i + 47 := by
  intro i hi
  have hi' : i < 248 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 47 ≤ n → n ≤ 294 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 47), ?_⟩
  have h := M_ok (n - 47) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 47 ≤ n → n + 47 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 47 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 47 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (47 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35152427
