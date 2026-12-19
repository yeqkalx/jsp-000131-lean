import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 11, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 11, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `271` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·99 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101116

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 11, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 99

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (11, 1),
   (16, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (11, 2), (3, 5), (16, 2), (3, 6), (9, 3),
   (10, 3), (11, 3), (3, 7), (16, 3), (3, 8),
   (9, 4), (10, 4), (11, 4), (3, 9), (3, 10),
   (9, 5), (16, 4), (10, 5), (11, 5), (3, 11),
   (3, 12), (9, 6), (10, 6), (16, 5), (3, 13),
   (11, 6), (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 369 + 99 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     134, 138, 146, 135, 139, 147, 153, 162, 168, 176, 142, 150,
     154, 143, 151, 155, 166, 170, 178, 167, 171, 158, 185, 209,
     159, 224, 174, 182, 186, 175, 183, 187, 211, 217, 226, 232,
     240, 190, 214, 218, 191, 215, 219, 230, 234, 242, 231, 235,
     222, 249, 571, 223, 601, 238, 246, 250, 239, 247, 251, 575,
     599, 603, 614, 384]
  , [     254, 615, 385, 255, 633, 1071, 607, 1083, 386, 392, 400, 387,
     393, 401, 1110, 416, 1087, 390, 394, 402, 391, 395, 403, 409,
     418, 424, 432, 398, 406, 410, 399, 407, 411, 422, 426, 434,
     423, 427, 414, 441, 465, 415, 480, 430, 438, 442, 431, 439,
     443, 467, 473, 482, 488, 496, 446, 470, 474, 447, 471, 475,
     486, 490, 498, 487]
  , [     491, 478, 505, 699, 479, 729, 494, 502, 506, 495, 503, 507,
     703, 727, 731, 742, 746, 510, 743, 747, 511, 761, 1199, 735,
     1211, 750, 758, 762, 751, 759, 763, 1238, 1242, 1215, 1239, 896,
     766, 1258, 897, 767, 1259, 1246, 1273, 1595, 898, 904, 912, 899,
     905, 913, 1271, 928, 1599, 902, 906, 914, 903, 907, 915, 921,
     930, 936, 944, 910]
  , [     918, 922, 911, 919, 923, 934, 938, 946, 935, 939, 926, 953,
     977, 927, 992, 942, 950, 954, 943, 951, 955, 979, 985, 994,
     1000, 1008, 958, 982, 986, 959, 983, 987, 998, 1002, 1010, 999,
     1003, 990, 1017, 1455, 991, 1467, 1006, 1014, 1018, 1007, 1015, 1019,
     1494, 1498, 1471, 1495, 1499, 1022, 1514, 1522, 1023, 1515, 1502, 1529,
     1723, 1503, 1753, 1518]
  , [     1526, 1530, 1519, 1527, 1531, 1727, 1751, 1755, 1766, 1770, 1534, 1767,
     1771, 1535, 1785]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 271,
    maskSum lsU (getMask i) = i + 99 := by decide

theorem M_ok : ∀ i ∈ Finset.range 271,
    maskSum lsU (getMask i) = i + 99 := by
  intro i hi
  have hi' : i < 271 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 99 ≤ n → n ≤ 369 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 99), ?_⟩
  have h := M_ok (n - 99) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 99 ≤ n → n + 99 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 99 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 99 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (99 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101116
