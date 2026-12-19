import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `180` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·117 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458912

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 117

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (12, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (12, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (12, 2), (4, 4), (8, 3), (5, 4),
   (9, 3), (4, 5), (12, 3), (5, 5), (4, 6),
   (8, 4), (9, 4), (5, 6), (4, 7), (12, 4),
   (8, 5), (9, 5), (4, 8), (5, 7), (12, 5),
   (4, 9), (8, 6), (5, 8), (9, 6), (4, 10),
   (5, 9), (8, 7), (12, 6), (4, 11), (9, 7),
   (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 296 + 117 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     229, 191, 219, 586, 241, 221, 222, 587, 244, 237, 223, 384,
     245, 246, 239, 385, 386, 247, 251, 388, 387, 253, 254, 389,
     390, 394, 255, 401, 391, 395, 630, 404, 397, 398, 631, 405,
     406, 399, 637, 421, 407, 411, 650, 433, 413, 414, 651, 436,
     429, 415, 458, 437, 438, 431, 459, 1102, 439, 443, 462, 1103,
     445, 446, 463, 1115]
  , [     485, 447, 475, 714, 497, 477, 478, 715, 500, 493, 479, 718,
     501, 502, 495, 719, 1156, 503, 507, 731, 1157, 509, 510, 734,
     1169, 756, 511, 735, 896, 757, 758, 751, 897, 898, 759, 763,
     900, 899, 765, 766, 901, 902, 906, 767, 913, 903, 907, 1226,
     916, 909, 910, 1227, 917, 918, 911, 1230, 933, 919, 923, 1231,
     945, 925, 926, 1243]
  , [     948, 941, 927, 970, 949, 950, 943, 971, 1408, 951, 955, 974,
     1409, 957, 958, 975, 1412, 997, 959, 987, 1413, 1009, 989, 990,
     1425, 1012, 1005, 991, 1428, 1013, 1014, 1007, 1429, 1430, 1015, 1019,
     1445, 1431, 1021, 1022, 1457, 1437, 1438, 1023, 1460, 1453, 1439, 1482,
     1461, 1462, 1455, 1483]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 180,
    maskSum lsU (getMask i) = i + 117 := by decide

theorem M_ok : ∀ i ∈ Finset.range 180,
    maskSum lsU (getMask i) = i + 117 := by
  intro i hi
  have hi' : i < 180 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 117 ≤ n → n ≤ 296 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 117), ?_⟩
  have h := M_ok (n - 117) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 117 ≤ n → n + 117 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 117 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 117 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (117 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458912
