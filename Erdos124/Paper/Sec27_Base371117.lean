import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `483` entries for the `10` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·43 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371117

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 43

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (17, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (17, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5),
   (17, 2), (7, 3), (3, 6), (11, 3), (3, 7),
   (7, 4), (17, 3), (3, 8), (11, 4), (7, 5),
   (3, 9), (3, 10), (17, 4), (7, 6), (11, 5),
   (3, 11), (3, 12), (7, 7), (17, 5), (3, 13),
   (11, 6), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 525 + 43 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     38, 30, 42, 39, 31, 43, 64, 45, 50, 65, 52, 46,
     56, 53, 47, 57, 67, 54, 69, 58, 55, 60, 59, 80,
     61, 71, 76, 75, 62, 77, 82, 63, 84, 78, 88, 85,
     79, 89, 128, 86, 98, 90, 87, 92, 91, 101, 93, 105,
     131, 102, 94, 106, 103, 95, 107, 144, 109, 114, 140, 116,
     110, 120, 117, 111]
  , [     121, 142, 118, 149, 122, 119, 124, 123, 162, 125, 151, 156,
     155, 126, 157, 169, 127, 166, 158, 170, 167, 159, 171, 192,
     173, 178, 193, 180, 174, 184, 181, 175, 185, 195, 182, 197,
     186, 183, 188, 187, 208, 189, 199, 204, 203, 190, 205, 210,
     191, 212, 206, 216, 213, 207, 217, 297, 214, 226, 218, 215,
     220, 219, 229, 221]
  , [     233, 306, 230, 222, 234, 231, 223, 235, 313, 237, 242, 325,
     244, 238, 248, 245, 239, 249, 327, 246, 331, 250, 247, 252,
     251, 340, 253, 344, 341, 335, 254, 384, 342, 255, 346, 343,
     348, 347, 357, 349, 361, 387, 358, 350, 362, 359, 351, 363,
     400, 365, 370, 396, 372, 366, 376, 373, 367, 377, 398, 374,
     405, 378, 375, 380]
  , [     379, 418, 381, 407, 412, 411, 382, 413, 425, 383, 422, 414,
     426, 423, 415, 427, 448, 429, 434, 449, 436, 430, 440, 437,
     431, 441, 451, 438, 453, 442, 439, 444, 443, 464, 445, 455,
     460, 459, 446, 461, 466, 447, 468, 462, 472, 469, 463, 473,
     541, 470, 482, 474, 471, 476, 475, 485, 477, 489, 557, 486,
     478, 490, 487, 479]
  , [     491, 559, 493, 498, 566, 500, 494, 504, 501, 495, 505, 573,
     502, 588, 506, 503, 508, 507, 575, 509, 590, 600, 597, 510,
     601, 640, 511, 610, 602, 599, 604, 603, 613, 605, 617, 643,
     614, 606, 618, 615, 607, 619, 656, 621, 626, 652, 628, 622,
     632, 629, 623, 633, 654, 630, 661, 634, 631, 636, 635, 674,
     637, 663, 668, 667]
  , [     638, 669, 681, 639, 678, 670, 682, 679, 671, 683, 704, 685,
     690, 705, 692, 686, 696, 693, 687, 697, 707, 694, 709, 698,
     695, 700, 699, 720, 701, 711, 716, 715, 702, 717, 722, 703,
     724, 718, 728, 725, 719, 729, 809, 726, 738, 730, 727, 732,
     731, 741, 733, 745, 818, 742, 734, 746, 743, 735, 747, 825,
     749, 754, 837, 756]
  , [     750, 760, 757, 751, 761, 839, 758, 843, 762, 759, 764, 763,
     852, 765, 856, 853, 847, 766, 896, 854, 767, 858, 855, 860,
     859, 869, 861, 873, 899, 870, 862, 874, 871, 863, 875, 912,
     877, 882, 908, 884, 878, 888, 885, 879, 889, 910, 886, 917,
     890, 887, 892, 891, 930, 893, 919, 924, 923, 894, 925, 937,
     895, 934, 926, 938]
  , [     935, 927, 939, 960, 941, 946, 961, 948, 942, 952, 949, 943,
     953, 963, 950, 965, 954, 951, 956, 955, 976, 957, 967, 972,
     971, 958, 973, 978, 959, 980, 974, 984, 981, 975, 985]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 483,
    maskSum lsU (getMask i) = i + 43 := by decide

theorem M_ok : ∀ i ∈ Finset.range 483,
    maskSum lsU (getMask i) = i + 43 := by
  intro i hi
  have hi' : i < 483 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 43 ≤ n → n ≤ 525 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 43), ?_⟩
  have h := M_ok (n - 43) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 43 ≤ n → n + 43 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 43 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 43 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (43 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base371117
