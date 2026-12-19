import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 13, 22, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 13, 22, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `181` entries for the `11` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·110 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3911132223

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 13, 22, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 110

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (22, 1), (23, 1), (3, 3), (3, 4), (9, 2),
   (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (13, 1),
   (22, 1), (23, 1), (3, 3), (3, 4), (9, 2),
   (11, 2), (13, 2), (3, 5), (22, 2), (23, 2),
   (3, 6), (9, 3), (11, 3), (3, 7), (13, 3),
   (3, 8), (9, 4), (22, 3), (23, 3), (11, 4),
   (3, 9), (13, 4), (3, 10), (9, 5), (11, 5),
   (3, 11), (22, 4), (23, 4), (13, 5), (3, 12),
   (9, 6), (3, 13), (11, 6), (3, 14), (9, 7),
   (13, 6), (22, 5), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 290 + 110 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     270, 385, 278, 271, 254, 279, 304, 255, 329, 305, 337, 294,
     326, 286, 295, 306, 287, 312, 307, 339, 313, 345, 302, 334,
     310, 303, 314, 311, 343, 315, 347, 410, 369, 432, 358, 318,
     350, 359, 319, 351, 376, 371, 434, 377, 440, 366, 467, 374,
     367, 378, 375, 438, 379, 442, 439, 471, 443, 475, 382, 497,
     1081, 383, 446, 478]
  , [     487, 447, 479, 504, 499, 1083, 505, 1178, 494, 775, 502, 495,
     506, 503, 833, 507, 1144, 782, 897, 790, 783, 510, 791, 816,
     511, 841, 817, 849, 806, 838, 798, 807, 818, 799, 824, 819,
     851, 825, 857, 814, 846, 822, 815, 826, 823, 855, 827, 859,
     922, 881, 944, 870, 830, 862, 871, 831, 863, 888, 883, 946,
     889, 952, 878, 979]
  , [     886, 879, 890, 887, 950, 891, 954, 951, 983, 955, 987, 894,
     1009, 1337, 895, 958, 990, 999, 959, 991, 1016, 1011, 1339, 1017,
     1434, 1006, 1456, 1014, 1007, 1018, 1015, 1343, 1019, 1400, 1395, 1458,
     1401, 1464, 1022, 1491, 1398, 1023, 1402, 1399, 1462, 1403, 1466, 1463,
     1495, 1467, 1499, 1406, 1521]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 181,
    maskSum lsU (getMask i) = i + 110 := by decide

theorem M_ok : ∀ i ∈ Finset.range 181,
    maskSum lsU (getMask i) = i + 110 := by
  intro i hi
  have hi' : i < 181 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 110 ≤ n → n ≤ 290 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 110), ?_⟩
  have h := M_ok (n - 110) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 110 ≤ n → n + 110 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 110 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 110 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (110 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3911132223
