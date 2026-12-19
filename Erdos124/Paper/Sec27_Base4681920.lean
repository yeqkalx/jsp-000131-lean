import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `410` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·22 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 22

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (4, 2), (19, 1),
   (20, 1), (6, 2), (4, 3), (8, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (4, 2), (19, 1),
   (20, 1), (6, 2), (4, 3), (8, 2), (6, 3),
   (4, 4), (19, 2), (20, 2), (8, 3), (4, 5),
   (6, 4), (4, 6), (8, 4), (19, 3), (6, 5),
   (20, 3), (4, 7), (8, 5), (6, 6), (4, 8),
   (19, 4), (20, 4), (4, 9), (8, 6), (6, 7),
   (4, 10), (6, 8), (8, 7), (19, 5), (20, 5),
   (4, 11), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 431 + 22 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     10, 17, 12, 18, 11, 20, 13, 19, 14, 21, 37, 22,
     15, 24, 40, 23, 39, 25, 41, 26, 42, 28, 44, 27,
     43, 29, 45, 30, 46, 53, 72, 31, 47, 56, 73, 55,
     74, 57, 76, 58, 75, 60, 77, 59, 78, 61, 101, 62,
     79, 88, 104, 63, 103, 89, 105, 90, 106, 92, 108, 91,
     107, 93, 109, 94]
  , [     110, 117, 140, 95, 111, 120, 141, 119, 142, 121, 165, 122,
     143, 124, 168, 123, 167, 125, 169, 126, 170, 156, 172, 127,
     171, 157, 173, 158, 174, 181, 200, 159, 175, 184, 201, 183,
     202, 185, 204, 186, 203, 188, 205, 187, 206, 189, 229, 190,
     207, 216, 232, 191, 231, 217, 233, 218, 234, 220, 236, 219,
     235, 221, 237, 222]
  , [     238, 245, 396, 223, 239, 248, 397, 247, 398, 249, 421, 250,
     399, 252, 424, 251, 423, 253, 425, 254, 426, 412, 428, 255,
     427, 413, 429, 414, 430, 437, 456, 415, 431, 440, 457, 439,
     458, 441, 460, 442, 459, 444, 461, 443, 462, 445, 485, 446,
     463, 472, 488, 447, 487, 473, 489, 474, 490, 476, 492, 475,
     491, 477, 493, 478]
  , [     494, 501, 512, 479, 495, 504, 513, 503, 514, 505, 516, 506,
     515, 508, 517, 507, 518, 509, 520, 510, 519, 528, 521, 511,
     522, 529, 524, 530, 523, 532, 525, 531, 526, 533, 549, 534,
     527, 536, 552, 535, 551, 537, 553, 538, 554, 540, 556, 539,
     555, 541, 557, 542, 558, 565, 584, 543, 559, 568, 585, 567,
     586, 569, 588, 570]
  , [     587, 572, 589, 571, 590, 573, 613, 574, 591, 600, 616, 575,
     615, 601, 617, 602, 618, 604, 620, 603, 619, 605, 621, 606,
     622, 629, 652, 607, 623, 632, 653, 631, 654, 633, 677, 634,
     655, 636, 680, 635, 679, 637, 681, 638, 682, 668, 684, 639,
     683, 669, 685, 670, 686, 693, 712, 671, 687, 696, 713, 695,
     714, 697, 716, 698]
  , [     715, 700, 717, 699, 718, 701, 741, 702, 719, 728, 744, 703,
     743, 729, 745, 730, 746, 732, 748, 731, 747, 733, 749, 734,
     750, 757, 908, 735, 751, 760, 909, 759, 910, 761, 933, 762,
     911, 764, 936, 763, 935, 765, 937, 766, 938, 924, 940, 767,
     939, 925, 941, 926, 942, 949, 968, 927, 943, 952, 969, 951,
     970, 953, 972, 954]
  , [     971, 956, 973, 955, 974, 957, 997, 958, 975, 984, 1000, 959,
     999, 985, 1001, 986, 1002, 988, 1004, 987, 1003, 989, 1005, 990,
     1006, 1013]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 410,
    maskSum lsU (getMask i) = i + 22 := by decide

theorem M_ok : ∀ i ∈ Finset.range 410,
    maskSum lsU (getMask i) = i + 22 := by
  intro i hi
  have hi' : i < 410 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 22 ≤ n → n ≤ 431 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 22), ?_⟩
  have h := M_ok (n - 22) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 22 ≤ n → n + 22 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 22 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 22 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (22 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681920
