import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `241` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·24 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691026

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 24

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (26, 2), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (26, 3), (3, 9),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (6, 7), (26, 4), (3, 12), (9, 6), (10, 6),
   (3, 13), (6, 8), (3, 14), (9, 7), (10, 7),
   (6, 9), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 264 + 24 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     14, 22, 32, 15, 23, 33, 65, 29, 34, 66, 30, 35,
     48, 31, 37, 49, 81, 38, 50, 82, 39, 51, 83, 45,
     53, 85, 46, 54, 86, 47, 55, 87, 97, 61, 93, 98,
     62, 94, 99, 63, 95, 101, 113, 157, 102, 114, 158, 103,
     115, 159, 109, 117, 209, 110, 118, 210, 111, 119, 211, 173,
     125, 213, 174, 126]
  , [     214, 175, 127, 215, 225, 189, 221, 226, 190, 222, 227, 191,
     223, 229, 241, 277, 230, 242, 278, 231, 243, 279, 237, 245,
     285, 238, 246, 286, 239, 247, 287, 293, 253, 337, 294, 254,
     338, 295, 255, 339, 301, 309, 341, 302, 310, 342, 303, 311,
     343, 353, 317, 349, 354, 318, 350, 355, 319, 351, 357, 369,
     413, 358, 370, 414]
  , [     359, 371, 415, 365, 373, 465, 366, 374, 466, 367, 375, 467,
     429, 381, 469, 430, 382, 470, 431, 383, 471, 481, 445, 477,
     482, 446, 478, 483, 447, 479, 485, 497, 789, 486, 498, 790,
     487, 499, 791, 493, 501, 797, 494, 502, 798, 495, 503, 799,
     805, 509, 849, 806, 510, 850, 807, 511, 851, 813, 821, 853,
     814, 822, 854, 815]
  , [     823, 855, 865, 829, 861, 866, 830, 862, 867, 831, 863, 869,
     881, 925, 870, 882, 926, 871, 883, 927, 877, 885, 977, 878,
     886, 978, 879, 887, 979, 941, 893, 981, 942, 894, 982, 943,
     895, 983, 993, 957, 989, 994, 958, 990, 995, 959, 991, 997,
     1009]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 241,
    maskSum lsU (getMask i) = i + 24 := by decide

theorem M_ok : ∀ i ∈ Finset.range 241,
    maskSum lsU (getMask i) = i + 24 := by
  intro i hi
  have hi' : i < 241 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 24 ≤ n → n ≤ 264 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 24), ?_⟩
  have h := M_ok (n - 24) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 24 ≤ n → n + 24 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 24 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 24 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (24 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691026
