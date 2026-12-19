import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 12, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 12, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `286` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·128 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111214

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 12, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 128

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2), (14, 2), (4, 4), (5, 4), (4, 5),
   (11, 3), (12, 3), (14, 3), (5, 5), (4, 6),
   (11, 4), (5, 6), (4, 7), (12, 4), (14, 4),
   (4, 8), (5, 7), (11, 5), (12, 5), (4, 9),
   (5, 8), (14, 5), (4, 10), (11, 6), (5, 9),
   (12, 6), (4, 11), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 413 + 128 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     236, 513, 221, 222, 237, 238, 245, 223, 250, 239, 266, 247,
     251, 263, 252, 529, 268, 519, 253, 254, 269, 270, 277, 255,
     282, 271, 298, 279, 283, 295, 284, 535, 300, 325, 285, 286,
     301, 302, 309, 287, 314, 303, 565, 311, 315, 333, 316, 341,
     342, 346, 317, 318, 343, 347, 359, 319, 599, 364, 615, 349,
     350, 365, 366, 373]
  , [     351, 378, 367, 629, 375, 379, 623, 380, 389, 390, 394, 381,
     382, 391, 395, 637, 383, 647, 404, 408, 397, 398, 405, 406,
     410, 399, 426, 407, 411, 423, 412, 663, 428, 453, 413, 414,
     429, 430, 437, 415, 442, 431, 693, 439, 443, 461, 444, 469,
     470, 474, 445, 446, 471, 475, 487, 447, 727, 492, 743, 477,
     478, 493, 494, 501]
  , [     479, 506, 495, 757, 503, 507, 751, 508, 759, 763, 775, 509,
     510, 780, 1215, 765, 511, 781, 782, 789, 767, 794, 783, 810,
     791, 795, 807, 796, 1275, 812, 837, 797, 798, 813, 814, 821,
     799, 826, 815, 1279, 823, 827, 845, 828, 853, 854, 858, 829,
     830, 855, 859, 871, 831, 1326, 876, 1311, 861, 862, 877, 878,
     885, 863, 890, 879]
  , [     1366, 887, 891, 1342, 892, 901, 902, 906, 893, 894, 903, 907,
     1374, 895, 1390, 916, 920, 909, 910, 917, 918, 922, 911, 938,
     919, 923, 935, 924, 1406, 940, 965, 925, 926, 941, 942, 949,
     927, 954, 943, 1430, 951, 955, 973, 956, 981, 982, 986, 957,
     958, 983, 987, 999, 959, 1454, 1004, 1439, 989, 990, 1005, 1006,
     1013, 991, 1018, 1007]
  , [     1494, 1015, 1019, 1470, 1020, 1499, 1511, 1471, 1021, 1022, 1767, 1501,
     1502, 1023, 1518, 1525, 1503, 1530, 1519, 1781, 1527, 1531, 1775, 1532,
     1783, 1787, 1799, 1533, 1534, 1804]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 286,
    maskSum lsU (getMask i) = i + 128 := by decide

theorem M_ok : ∀ i ∈ Finset.range 286,
    maskSum lsU (getMask i) = i + 128 := by
  intro i hi
  have hi' : i < 286 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 128 ≤ n → n ≤ 413 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 128), ?_⟩
  have h := M_ok (n - 128) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 128 ≤ n → n + 128 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 128 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 128 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (128 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111214
