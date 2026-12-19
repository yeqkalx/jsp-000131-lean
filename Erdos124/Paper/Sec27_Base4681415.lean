import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `388` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·18 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 18

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (14, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (14, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (14, 2),
   (6, 3), (15, 2), (4, 4), (8, 3), (4, 5),
   (6, 4), (14, 3), (15, 3), (4, 6), (8, 4),
   (6, 5), (4, 7), (8, 5), (14, 4), (6, 6),
   (15, 4), (4, 8), (4, 9), (8, 6), (6, 7),
   (14, 5), (15, 5), (4, 10), (6, 8), (8, 7),
   (4, 11), (14, 6), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 405 + 18 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     7, 17, 10, 18, 12, 20, 11, 19, 13, 21, 14, 22,
     38, 48, 15, 23, 39, 26, 42, 28, 44, 27, 43, 29,
     45, 30, 46, 54, 67, 31, 47, 55, 70, 58, 96, 60,
     71, 59, 74, 61, 76, 62, 75, 83, 77, 63, 78, 86,
     102, 112, 79, 87, 103, 90, 106, 92, 108, 91, 107, 93,
     109, 94, 110, 118]
  , [     135, 95, 111, 119, 140, 122, 139, 124, 141, 123, 142, 125,
     166, 126, 143, 151, 167, 127, 170, 156, 172, 155, 171, 157,
     173, 158, 174, 182, 195, 159, 175, 183, 198, 186, 224, 188,
     199, 187, 202, 189, 204, 190, 203, 211, 205, 191, 206, 214,
     230, 240, 207, 215, 231, 218, 234, 220, 236, 219, 235, 221,
     237, 222, 238, 246]
  , [     391, 223, 239, 247, 396, 250, 395, 252, 397, 251, 398, 253,
     422, 254, 399, 407, 423, 255, 426, 412, 428, 411, 427, 413,
     429, 414, 430, 438, 451, 415, 431, 439, 454, 442, 480, 444,
     455, 443, 458, 445, 460, 446, 459, 467, 461, 447, 462, 470,
     486, 496, 463, 471, 487, 474, 490, 476, 492, 475, 491, 477,
     493, 478, 494, 502]
  , [     518, 479, 495, 503, 519, 506, 522, 508, 524, 507, 523, 509,
     525, 510, 526, 534, 550, 511, 527, 535, 551, 538, 554, 540,
     556, 539, 555, 541, 557, 542, 558, 566, 579, 543, 559, 567,
     582, 570, 608, 572, 583, 571, 586, 573, 588, 574, 587, 595,
     589, 575, 590, 598, 614, 624, 591, 599, 615, 602, 618, 604,
     620, 603, 619, 605]
  , [     621, 606, 622, 630, 647, 607, 623, 631, 652, 634, 651, 636,
     653, 635, 654, 637, 678, 638, 655, 663, 679, 639, 682, 668,
     684, 667, 683, 669, 685, 670, 686, 694, 707, 671, 687, 695,
     710, 698, 736, 700, 711, 699, 714, 701, 716, 702, 715, 723,
     717, 703, 718, 726, 742, 752, 719, 727, 743, 730, 746, 732,
     748, 731, 747, 733]
  , [     749, 734, 750, 758, 903, 735, 751, 759, 908, 762, 907, 764,
     909, 763, 910, 765, 934, 766, 911, 919, 935, 767, 938, 924,
     940, 923, 939, 925, 941, 926, 942, 950, 963, 927, 943, 951,
     966, 954, 992, 956, 967, 955, 970, 957, 972, 958, 971, 979,
     973, 959, 974, 982, 998, 1008, 975, 983, 999, 986, 1002, 988,
     1004, 987, 1003, 989]
  , [     1005, 990, 1006, 1014]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 388,
    maskSum lsU (getMask i) = i + 18 := by decide

theorem M_ok : ∀ i ∈ Finset.range 388,
    maskSum lsU (getMask i) = i + 18 := by
  intro i hi
  have hi' : i < 388 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 18 ≤ n → n ≤ 405 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 18), ?_⟩
  have h := M_ok (n - 18) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 18 ≤ n → n + 18 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 18 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 18 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (18 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681415
