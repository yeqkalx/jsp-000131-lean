import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 14, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 14, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `384` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·22 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681419

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 14, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 22

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (14, 1), (4, 2),
   (19, 1), (6, 2), (4, 3), (8, 2), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (14, 1), (4, 2),
   (19, 1), (6, 2), (4, 3), (8, 2), (14, 2),
   (6, 3), (4, 4), (19, 2), (8, 3), (4, 5),
   (6, 4), (14, 3), (4, 6), (8, 4), (19, 3),
   (6, 5), (4, 7), (8, 5), (14, 4), (6, 6),
   (4, 8), (19, 4), (4, 9), (8, 6), (6, 7),
   (14, 5), (4, 10), (6, 8), (8, 7), (19, 5),
   (4, 11), (14, 6), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 405 + 22 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     12, 33, 11, 34, 13, 36, 14, 35, 22, 37, 15, 38,
     23, 48, 26, 39, 28, 42, 27, 44, 29, 43, 30, 45,
     67, 46, 31, 54, 70, 47, 80, 55, 71, 58, 74, 60,
     76, 59, 75, 61, 77, 62, 78, 99, 86, 63, 79, 102,
     87, 112, 90, 103, 92, 106, 91, 108, 93, 107, 94, 109,
     135, 110, 95, 118]
  , [     140, 111, 139, 119, 141, 122, 142, 124, 150, 123, 143, 125,
     151, 126, 154, 167, 156, 127, 155, 172, 157, 171, 158, 173,
     195, 174, 159, 182, 198, 175, 208, 183, 199, 186, 202, 188,
     204, 187, 203, 189, 205, 190, 206, 227, 214, 191, 207, 230,
     215, 240, 218, 231, 220, 234, 219, 236, 221, 235, 222, 237,
     391, 238, 223, 246]
  , [     396, 239, 395, 247, 397, 250, 398, 252, 406, 251, 399, 253,
     407, 254, 410, 423, 412, 255, 411, 428, 413, 427, 414, 429,
     451, 430, 415, 438, 454, 431, 464, 439, 455, 442, 458, 444,
     460, 443, 459, 445, 461, 446, 462, 483, 470, 447, 463, 486,
     471, 496, 474, 487, 476, 490, 475, 492, 477, 491, 478, 493,
     518, 494, 479, 502]
  , [     519, 495, 522, 503, 524, 506, 523, 508, 525, 507, 526, 509,
     534, 510, 527, 550, 535, 511, 538, 551, 540, 554, 539, 556,
     541, 555, 542, 557, 579, 558, 543, 566, 582, 559, 592, 567,
     583, 570, 586, 572, 588, 571, 587, 573, 589, 574, 590, 611,
     598, 575, 591, 614, 599, 624, 602, 615, 604, 618, 603, 620,
     605, 619, 606, 621]
  , [     647, 622, 607, 630, 652, 623, 651, 631, 653, 634, 654, 636,
     662, 635, 655, 637, 663, 638, 666, 679, 668, 639, 667, 684,
     669, 683, 670, 685, 707, 686, 671, 694, 710, 687, 720, 695,
     711, 698, 714, 700, 716, 699, 715, 701, 717, 702, 718, 739,
     726, 703, 719, 742, 727, 752, 730, 743, 732, 746, 731, 748,
     733, 747, 734, 749]
  , [     903, 750, 735, 758, 908, 751, 907, 759, 909, 762, 910, 764,
     918, 763, 911, 765, 919, 766, 922, 935, 924, 767, 923, 940,
     925, 939, 926, 941, 963, 942, 927, 950, 966, 943, 976, 951,
     967, 954, 970, 956, 972, 955, 971, 957, 973, 958, 974, 995,
     982, 959, 975, 998, 983, 1008, 986, 999, 988, 1002, 987, 1004,
     989, 1003, 990, 1005]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 384,
    maskSum lsU (getMask i) = i + 22 := by decide

theorem M_ok : ∀ i ∈ Finset.range 384,
    maskSum lsU (getMask i) = i + 22 := by
  intro i hi
  have hi' : i < 384 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 22 ≤ n → n ≤ 405 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base4681419
