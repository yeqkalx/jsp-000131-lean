import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `171` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·122 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458913

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 122

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (13, 2), (4, 4), (8, 3), (5, 4),
   (9, 3), (4, 5), (13, 3), (5, 5), (4, 6),
   (8, 4), (9, 4), (5, 6), (4, 7), (13, 4),
   (8, 5), (9, 5), (4, 8), (5, 7), (4, 9),
   (8, 6), (13, 5), (5, 8), (9, 6), (4, 10),
   (5, 9), (8, 7), (4, 11), (9, 7), (13, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 292 + 122 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     231, 221, 222, 1024, 237, 238, 223, 1025, 245, 239, 250, 386,
     613, 247, 251, 387, 1030, 253, 254, 390, 394, 621, 255, 391,
     395, 629, 417, 397, 398, 1039, 420, 405, 399, 410, 421, 422,
     407, 411, 1054, 423, 413, 414, 1055, 429, 430, 415, 1082, 437,
     431, 442, 666, 481, 439, 443, 667, 484, 445, 446, 474, 485,
     486, 447, 475, 1118]
  , [     487, 477, 478, 1119, 493, 494, 479, 1146, 501, 495, 506, 730,
     741, 503, 507, 731, 1158, 509, 510, 734, 1159, 749, 511, 735,
     1165, 757, 751, 762, 898, 1167, 759, 763, 899, 1175, 765, 766,
     902, 906, 1182, 767, 903, 907, 1183, 929, 909, 910, 1210, 932,
     917, 911, 922, 933, 934, 919, 923, 1242, 935, 925, 926, 1243,
     941, 942, 927, 1246]
  , [     949, 943, 954, 1247, 993, 951, 955, 1274, 996, 957, 958, 986,
     997, 998, 959, 987, 1414, 999, 989, 990, 1415, 1005, 1006, 991,
     1421, 1013, 1007, 1018, 1429, 1423, 1015, 1019, 1446, 1431, 1021, 1022,
     1447, 1437, 1438, 1023, 1453, 1454, 1439]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 171,
    maskSum lsU (getMask i) = i + 122 := by decide

theorem M_ok : ∀ i ∈ Finset.range 171,
    maskSum lsU (getMask i) = i + 122 := by
  intro i hi
  have hi' : i < 171 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 122 ≤ n → n ≤ 292 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 122), ?_⟩
  have h := M_ok (n - 122) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 122 ≤ n → n + 122 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 122 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 122 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (122 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458913
