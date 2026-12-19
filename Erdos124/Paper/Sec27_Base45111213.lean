import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `277` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·132 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 132

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2), (13, 2), (4, 4), (5, 4), (4, 5),
   (11, 3), (12, 3), (13, 3), (5, 5), (4, 6),
   (11, 4), (5, 6), (4, 7), (12, 4), (13, 4),
   (4, 8), (5, 7), (11, 5), (12, 5), (4, 9),
   (13, 5), (5, 8), (4, 10), (11, 6), (5, 9),
   (12, 6), (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 408 + 132 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     237, 238, 223, 250, 261, 239, 247, 251, 517, 252, 267, 275,
     268, 253, 254, 531, 269, 270, 255, 282, 293, 271, 279, 283,
     549, 284, 299, 307, 300, 285, 286, 330, 301, 302, 287, 314,
     339, 303, 311, 315, 595, 316, 334, 342, 346, 317, 318, 343,
     347, 573, 319, 363, 371, 364, 349, 350, 627, 365, 366, 351,
     378, 621, 367, 375]
  , [     379, 392, 380, 631, 389, 390, 381, 382, 645, 391, 395, 383,
     396, 404, 408, 639, 397, 398, 406, 410, 421, 399, 407, 411,
     677, 412, 427, 435, 428, 413, 414, 458, 429, 430, 415, 442,
     467, 431, 439, 443, 723, 444, 462, 470, 474, 445, 446, 471,
     475, 701, 447, 491, 499, 492, 477, 478, 755, 493, 494, 479,
     506, 749, 495, 503]
  , [     507, 773, 508, 759, 763, 1214, 509, 510, 787, 780, 765, 511,
     1260, 781, 782, 767, 794, 805, 783, 791, 795, 1263, 796, 811,
     819, 812, 797, 798, 842, 813, 814, 799, 826, 851, 815, 823,
     827, 1295, 828, 846, 854, 858, 829, 830, 855, 859, 1310, 831,
     875, 883, 876, 861, 862, 1327, 877, 878, 863, 890, 1358, 879,
     887, 891, 904, 892]
  , [     1371, 901, 902, 893, 894, 1388, 903, 907, 895, 908, 916, 920,
     1402, 909, 910, 918, 922, 933, 911, 919, 923, 1414, 924, 939,
     947, 940, 925, 926, 970, 941, 942, 927, 954, 979, 943, 951,
     955, 1423, 956, 974, 982, 986, 957, 958, 983, 987, 1438, 959,
     1003, 1011, 1004, 989, 990, 1455, 1005, 1006, 991, 1018, 1486, 1007,
     1015, 1019, 1470, 1020]
  , [     1499, 1725, 1471, 1021, 1022, 1516, 1501, 1502, 1023, 1517, 1518, 1503,
     1530, 1773, 1519, 1527, 1531, 1797, 1532, 1783, 1787]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 277,
    maskSum lsU (getMask i) = i + 132 := by decide

theorem M_ok : ∀ i ∈ Finset.range 277,
    maskSum lsU (getMask i) = i + 132 := by
  intro i hi
  have hi' : i < 277 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 132 ≤ n → n ≤ 408 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 132), ?_⟩
  have h := M_ok (n - 132) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 132 ≤ n → n + 132 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 132 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 132 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (132 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111213
