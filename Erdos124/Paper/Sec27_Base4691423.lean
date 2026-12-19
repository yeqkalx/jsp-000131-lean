import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 9, 14, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 9, 14, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `360` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·45 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4691423

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 9, 14, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 45

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (14, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (9, 2), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (14, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (9, 2), (14, 2),
   (6, 3), (4, 4), (23, 2), (9, 3), (4, 5),
   (6, 4), (14, 3), (4, 6), (9, 4), (6, 5),
   (23, 3), (4, 7), (14, 4), (6, 6), (9, 5),
   (4, 8), (4, 9), (23, 4), (6, 7), (9, 6),
   (14, 5), (4, 10), (6, 8), (4, 11), (9, 7),
   (23, 5), (14, 6), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 404 + 45 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 44, 43, 52, 31, 45, 70, 46, 56, 54, 71, 47,
     57, 55, 58, 75, 84, 60, 59, 128, 78, 61, 86, 62,
     79, 89, 87, 63, 104, 102, 92, 91, 105, 103, 93, 144,
     94, 108, 107, 116, 95, 109, 140, 110, 120, 118, 141, 111,
     121, 119, 122, 164, 143, 124, 123, 154, 168, 125, 156, 126,
     169, 167, 157, 127]
  , [     158, 172, 171, 180, 159, 173, 198, 174, 184, 182, 199, 175,
     185, 183, 186, 203, 212, 188, 187, 299, 206, 189, 214, 190,
     207, 217, 215, 191, 232, 230, 220, 219, 233, 231, 221, 315,
     222, 236, 235, 244, 223, 237, 345, 238, 248, 246, 358, 239,
     249, 247, 250, 349, 400, 252, 251, 363, 372, 253, 365, 254,
     366, 376, 374, 255]
  , [     367, 377, 375, 378, 420, 399, 380, 379, 410, 424, 381, 412,
     382, 425, 423, 413, 383, 414, 428, 427, 436, 415, 429, 454,
     430, 440, 438, 455, 431, 441, 439, 442, 459, 468, 444, 443,
     517, 462, 445, 470, 446, 463, 473, 471, 447, 488, 486, 476,
     475, 489, 487, 477, 526, 478, 492, 491, 500, 479, 493, 538,
     494, 504, 502, 539]
  , [     495, 505, 503, 506, 542, 556, 508, 507, 543, 557, 509, 558,
     510, 566, 583, 559, 511, 567, 570, 587, 596, 572, 571, 640,
     590, 573, 598, 574, 591, 601, 599, 575, 616, 614, 604, 603,
     617, 615, 605, 656, 606, 620, 619, 628, 607, 621, 652, 622,
     632, 630, 653, 623, 633, 631, 634, 676, 655, 636, 635, 666,
     680, 637, 668, 638]
  , [     681, 679, 669, 639, 670, 684, 683, 692, 671, 685, 710, 686,
     696, 694, 711, 687, 697, 695, 698, 715, 724, 700, 699, 811,
     718, 701, 726, 702, 719, 729, 727, 703, 744, 742, 732, 731,
     745, 743, 733, 827, 734, 748, 747, 756, 735, 749, 857, 750,
     760, 758, 870, 751, 761, 759, 762, 861, 912, 764, 763, 875,
     884, 765, 877, 766]
  , [     878, 888, 886, 767, 879, 889, 887, 890, 932, 911, 892, 891,
     922, 936, 893, 924, 894, 937, 935, 925, 895, 926, 940, 939,
     948, 927, 941, 966, 942, 952, 950, 967, 943, 953, 951, 954,
     971, 980, 956, 955]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 360,
    maskSum lsU (getMask i) = i + 45 := by decide

theorem M_ok : ∀ i ∈ Finset.range 360,
    maskSum lsU (getMask i) = i + 45 := by
  intro i hi
  have hi' : i < 360 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 45 ≤ n → n ≤ 404 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 45), ?_⟩
  have h := M_ok (n - 45) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 45 ≤ n → n + 45 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 45 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 45 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (45 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4691423
