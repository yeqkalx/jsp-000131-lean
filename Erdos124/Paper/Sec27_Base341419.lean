import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 14, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 14, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `384` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341419

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 14, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (19, 1), (3, 3), (4, 3), (3, 4), (14, 2),
   (3, 5), (4, 4), (19, 2), (3, 6), (4, 5),
   (3, 7), (14, 3), (4, 6), (3, 8), (19, 3),
   (4, 7), (3, 9), (14, 4), (3, 10), (4, 8),
   (19, 4), (3, 11), (4, 9), (3, 12), (14, 5),
   (4, 10), (3, 13), (19, 5), (4, 11), (3, 14),
   (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 408 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     20, 13, 14, 21, 22, 15, 37, 23, 25, 26, 39, 41,
     27, 49, 28, 43, 72, 29, 30, 52, 45, 31, 53, 54,
     47, 76, 55, 57, 58, 78, 85, 59, 79, 60, 87, 89,
     61, 62, 105, 91, 63, 92, 107, 130, 93, 94, 116, 109,
     95, 117, 118, 111, 134, 119, 121, 122, 137, 138, 123, 146,
     124, 161, 140, 125]
  , [     126, 141, 142, 127, 150, 143, 165, 151, 153, 154, 167, 169,
     155, 177, 156, 171, 200, 157, 158, 180, 173, 159, 181, 182,
     175, 204, 183, 185, 186, 206, 213, 187, 207, 188, 215, 217,
     189, 190, 233, 219, 191, 220, 235, 311, 221, 222, 244, 237,
     223, 245, 246, 239, 345, 247, 249, 250, 347, 319, 251, 363,
     252, 349, 350, 253]
  , [     254, 351, 373, 255, 367, 390, 375, 377, 378, 393, 394, 379,
     402, 380, 417, 396, 381, 382, 397, 398, 383, 406, 399, 421,
     407, 409, 410, 423, 425, 411, 433, 412, 427, 456, 413, 414,
     436, 429, 415, 437, 438, 431, 460, 439, 441, 442, 462, 469,
     443, 463, 444, 471, 473, 445, 446, 489, 475, 447, 476, 491,
     521, 477, 478, 500]
  , [     493, 479, 501, 502, 495, 525, 503, 505, 506, 527, 549, 507,
     537, 508, 551, 553, 509, 510, 540, 555, 511, 541, 542, 564,
     557, 543, 565, 566, 559, 588, 567, 569, 570, 590, 597, 571,
     591, 572, 599, 601, 573, 574, 617, 603, 575, 604, 619, 642,
     605, 606, 628, 621, 607, 629, 630, 623, 646, 631, 633, 634,
     649, 650, 635, 658]
  , [     636, 673, 652, 637, 638, 653, 654, 639, 662, 655, 677, 663,
     665, 666, 679, 681, 667, 689, 668, 683, 712, 669, 670, 692,
     685, 671, 693, 694, 687, 716, 695, 697, 698, 718, 725, 699,
     719, 700, 727, 729, 701, 702, 745, 731, 703, 732, 747, 823,
     733, 734, 756, 749, 735, 757, 758, 751, 857, 759, 761, 762,
     859, 831, 763, 875]
  , [     764, 861, 862, 765, 766, 863, 885, 767, 879, 902, 887, 889,
     890, 905, 906, 891, 914, 892, 929, 908, 893, 894, 909, 910,
     895, 918, 911, 933, 919, 921, 922, 935, 937, 923, 945, 924,
     939, 968, 925, 926, 948, 941, 927, 949, 950, 943, 972, 951,
     953, 954, 974, 981, 955, 975, 956, 983, 985, 957, 958, 1001,
     987, 959, 988, 1003]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 384,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 384,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 384 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 408 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 25), ?_⟩
  have h := M_ok (n - 25) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 25 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 25 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (25 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341419
