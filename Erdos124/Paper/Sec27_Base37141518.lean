import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 14, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 14, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `378` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·21 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37141518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 14, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 21

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (15, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (15, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (14, 2),
   (15, 2), (3, 5), (18, 2), (7, 3), (3, 6),
   (3, 7), (7, 4), (14, 3), (15, 3), (18, 3),
   (3, 8), (7, 5), (3, 9), (14, 4), (15, 4),
   (3, 10), (18, 4), (7, 6), (3, 11), (3, 12),
   (14, 5), (15, 5), (7, 7), (3, 13), (18, 5),
   (3, 14), (7, 8), (14, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 398 + 21 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     10, 18, 12, 11, 19, 13, 21, 35, 24, 14, 22, 25,
     15, 23, 41, 26, 39, 28, 27, 50, 29, 43, 51, 45,
     30, 71, 56, 31, 54, 57, 47, 55, 77, 58, 99, 60,
     59, 86, 61, 79, 87, 105, 62, 103, 92, 63, 114, 93,
     107, 115, 109, 94, 139, 120, 95, 118, 121, 111, 119, 150,
     122, 143, 124, 123]
  , [     154, 125, 156, 155, 178, 126, 171, 179, 127, 158, 199, 184,
     159, 182, 185, 175, 183, 205, 186, 227, 188, 187, 214, 189,
     207, 215, 233, 190, 231, 220, 191, 242, 221, 235, 243, 237,
     222, 285, 248, 223, 246, 249, 239, 247, 287, 250, 313, 252,
     251, 333, 253, 355, 316, 315, 254, 317, 335, 255, 361, 318,
     359, 348, 319, 370]
  , [     349, 363, 371, 365, 350, 395, 376, 351, 374, 377, 367, 375,
     406, 378, 399, 380, 379, 410, 381, 412, 411, 434, 382, 427,
     435, 383, 414, 455, 440, 415, 438, 441, 431, 439, 461, 442,
     483, 444, 443, 470, 445, 463, 471, 489, 446, 487, 476, 447,
     498, 477, 491, 499, 493, 478, 514, 504, 479, 502, 505, 495,
     503, 520, 506, 518]
  , [     508, 507, 519, 509, 522, 530, 524, 510, 531, 525, 511, 547,
     536, 526, 534, 537, 527, 535, 553, 538, 551, 540, 539, 562,
     541, 555, 563, 557, 542, 583, 568, 543, 566, 569, 559, 567,
     589, 570, 611, 572, 571, 598, 573, 591, 599, 617, 574, 615,
     604, 575, 626, 605, 619, 627, 621, 606, 651, 632, 607, 630,
     633, 623, 631, 662]
  , [     634, 655, 636, 635, 666, 637, 668, 667, 690, 638, 683, 691,
     639, 670, 711, 696, 671, 694, 697, 687, 695, 717, 698, 739,
     700, 699, 726, 701, 719, 727, 745, 702, 743, 732, 703, 754,
     733, 747, 755, 749, 734, 797, 760, 735, 758, 761, 751, 759,
     799, 762, 825, 764, 763, 845, 765, 867, 828, 827, 766, 829,
     847, 767, 873, 830]
  , [     871, 860, 831, 882, 861, 875, 883, 877, 862, 907, 888, 863,
     886, 889, 879, 887, 918, 890, 911, 892, 891, 922, 893, 924,
     923, 946, 894, 939, 947, 895, 926, 967, 952, 927, 950, 953,
     943, 951, 973, 954, 995, 956, 955, 982, 957, 975, 983, 1001,
     958, 999, 988, 959, 1010, 989, 1003, 1011, 1005, 990]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 378,
    maskSum lsU (getMask i) = i + 21 := by decide

theorem M_ok : ∀ i ∈ Finset.range 378,
    maskSum lsU (getMask i) = i + 21 := by
  intro i hi
  have hi' : i < 378 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 21 ≤ n → n ≤ 398 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 21), ?_⟩
  have h := M_ok (n - 21) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 21 ≤ n → n + 21 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 21 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 21 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (21 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37141518
