import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 14, 19, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 14, 19, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `368` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·33 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37141928

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 14, 19, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 33

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (19, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (19, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (14, 2),
   (3, 5), (7, 3), (19, 2), (3, 6), (28, 2),
   (3, 7), (7, 4), (14, 3), (3, 8), (19, 3),
   (7, 5), (3, 9), (28, 3), (14, 4), (3, 10),
   (7, 6), (19, 4), (3, 11), (3, 12), (14, 5),
   (28, 4), (7, 7), (3, 13), (19, 5), (3, 14),
   (7, 8), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 400 + 33 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 34, 22, 25, 35, 23, 37, 26, 40, 28, 27, 41,
     29, 39, 71, 42, 30, 44, 43, 31, 45, 77, 52, 51,
     46, 53, 85, 47, 79, 54, 57, 89, 55, 87, 58, 90,
     60, 59, 91, 61, 93, 103, 141, 62, 94, 108, 63, 95,
     109, 143, 116, 115, 110, 117, 151, 111, 154, 118, 121, 155,
     119, 157, 122, 199]
  , [     124, 123, 172, 125, 159, 173, 205, 126, 179, 174, 127, 213,
     175, 207, 182, 185, 217, 183, 215, 186, 218, 188, 187, 219,
     189, 221, 231, 283, 190, 222, 236, 191, 223, 237, 300, 244,
     243, 238, 245, 308, 239, 302, 246, 249, 303, 247, 310, 250,
     345, 252, 251, 314, 253, 316, 315, 347, 254, 349, 359, 255,
     318, 350, 364, 319]
  , [     351, 365, 399, 372, 371, 366, 373, 407, 367, 410, 374, 377,
     411, 375, 413, 378, 455, 380, 379, 428, 381, 415, 429, 461,
     382, 435, 430, 383, 469, 431, 463, 438, 441, 473, 439, 471,
     442, 474, 444, 443, 475, 445, 477, 487, 516, 446, 478, 492,
     447, 479, 493, 518, 500, 499, 494, 501, 522, 495, 524, 502,
     505, 525, 503, 532]
  , [     506, 526, 508, 507, 527, 509, 534, 537, 547, 510, 549, 538,
     511, 540, 539, 553, 541, 551, 583, 554, 542, 556, 555, 543,
     557, 589, 564, 563, 558, 565, 597, 559, 591, 566, 569, 601,
     567, 599, 570, 602, 572, 571, 603, 573, 605, 615, 653, 574,
     606, 620, 575, 607, 621, 655, 628, 627, 622, 629, 663, 623,
     666, 630, 633, 667]
  , [     631, 669, 634, 711, 636, 635, 684, 637, 671, 685, 717, 638,
     691, 686, 639, 725, 687, 719, 694, 697, 729, 695, 727, 698,
     730, 700, 699, 731, 701, 733, 743, 795, 702, 734, 748, 703,
     735, 749, 812, 756, 755, 750, 757, 820, 751, 814, 758, 761,
     815, 759, 822, 762, 857, 764, 763, 826, 765, 828, 827, 859,
     766, 861, 871, 767]
  , [     830, 862, 876, 831, 863, 877, 911, 884, 883, 878, 885, 919,
     879, 922, 886, 889, 923, 887, 925, 890, 967, 892, 891, 940,
     893, 927, 941, 973, 894, 947, 942, 895, 981, 943, 975, 950,
     953, 985, 951, 983, 954, 986, 956, 955, 987, 957, 989, 999]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 368,
    maskSum lsU (getMask i) = i + 33 := by decide

theorem M_ok : ∀ i ∈ Finset.range 368,
    maskSum lsU (getMask i) = i + 33 := by
  intro i hi
  have hi' : i < 368 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 33 ≤ n → n ≤ 400 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 33), ?_⟩
  have h := M_ok (n - 33) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 33 ≤ n → n + 33 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 33 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 33 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (33 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37141928
