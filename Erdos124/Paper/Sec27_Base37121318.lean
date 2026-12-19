import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 13, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 13, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `212` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·76 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121318

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 13, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 76

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (7, 4), (18, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (13, 4),
   (3, 10), (18, 4), (7, 6), (3, 11), (12, 5),
   (13, 5), (3, 12), (7, 7), (3, 13), (18, 5),
   (12, 6), (3, 14), (13, 6), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 287 + 76 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     111, 119, 150, 124, 123, 151, 125, 156, 155, 196, 126, 178,
     172, 127, 158, 173, 181, 159, 224, 174, 182, 204, 175, 183,
     205, 188, 187, 228, 189, 214, 229, 207, 190, 233, 220, 191,
     271, 221, 242, 236, 235, 222, 237, 245, 223, 299, 238, 246,
     309, 239, 247, 302, 252, 251, 303, 253, 333, 316, 315, 254,
     317, 342, 255, 335]
  , [     318, 361, 348, 319, 512, 349, 370, 364, 363, 350, 365, 373,
     351, 403, 366, 374, 517, 367, 375, 406, 380, 379, 407, 381,
     412, 411, 452, 382, 434, 428, 383, 414, 429, 437, 415, 480,
     430, 438, 460, 431, 439, 461, 444, 443, 484, 445, 470, 485,
     463, 446, 489, 476, 447, 559, 477, 498, 492, 491, 478, 493,
     501, 479, 591, 494]
  , [     502, 604, 495, 503, 605, 508, 507, 619, 509, 621, 629, 607,
     510, 622, 630, 511, 623, 631, 662, 636, 635, 663, 637, 668,
     667, 708, 638, 690, 684, 639, 670, 685, 693, 671, 736, 686,
     694, 716, 687, 695, 717, 700, 699, 740, 701, 726, 741, 719,
     702, 745, 732, 703, 783, 733, 754, 748, 747, 734, 749, 757,
     735, 811, 750, 758]
  , [     821, 751, 759, 814, 764, 763, 815, 765, 845, 828, 827, 766,
     829, 854, 767, 847, 830, 873, 860, 831]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 212,
    maskSum lsU (getMask i) = i + 76 := by decide

theorem M_ok : ∀ i ∈ Finset.range 212,
    maskSum lsU (getMask i) = i + 76 := by
  intro i hi
  have hi' : i < 212 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 76 ≤ n → n ≤ 287 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 76), ?_⟩
  have h := M_ok (n - 76) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 76 ≤ n → n + 76 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 76 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 76 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (76 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121318
