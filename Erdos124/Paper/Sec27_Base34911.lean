import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 9, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 9, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `277` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·75 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base34911

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 9, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 75

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (11, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (9, 2),
   (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (11, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (9, 2),
   (11, 2), (3, 5), (4, 4), (3, 6), (9, 3),
   (4, 5), (11, 3), (3, 7), (4, 6), (3, 8),
   (9, 4), (11, 4), (4, 7), (3, 9), (3, 10),
   (9, 5), (4, 8), (11, 5), (3, 11), (4, 9),
   (3, 12), (9, 6), (4, 10), (3, 13), (11, 6),
   (4, 11), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 351 + 75 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     125, 126, 134, 145, 127, 135, 256, 140, 161, 148, 141, 142,
     149, 150, 143, 260, 151, 165, 156, 177, 178, 157, 158, 172,
     268, 159, 173, 174, 181, 182, 175, 210, 183, 279, 188, 225,
     212, 189, 190, 213, 214, 191, 287, 215, 229, 220, 241, 242,
     221, 222, 236, 316, 223, 237, 238, 245, 246, 239, 319, 247,
     343, 252, 348, 369]
  , [     253, 254, 350, 364, 255, 351, 365, 366, 373, 374, 367, 1052,
     375, 387, 380, 388, 1068, 381, 382, 390, 401, 383, 391, 768,
     396, 417, 404, 397, 398, 405, 406, 399, 772, 407, 421, 412,
     433, 434, 413, 414, 428, 780, 415, 429, 430, 437, 438, 431,
     466, 439, 791, 444, 481, 468, 445, 446, 469, 470, 447, 799,
     471, 485, 476, 497]
  , [     498, 477, 478, 492, 828, 479, 493, 494, 501, 502, 495, 831,
     503, 855, 508, 860, 881, 509, 510, 862, 876, 511, 863, 877,
     878, 885, 886, 879, 1249, 887, 899, 892, 900, 1238, 893, 894,
     902, 913, 895, 903, 1266, 908, 929, 916, 909, 910, 917, 918,
     911, 1270, 919, 933, 924, 945, 946, 925, 926, 940, 1278, 927,
     941, 942, 949, 950]
  , [     943, 978, 951, 1391, 956, 993, 980, 957, 958, 981, 982, 959,
     1414, 983, 997, 988, 1009, 1010, 989, 990, 1004, 1422, 991, 1005,
     1006, 1013, 1014, 1007, 1436, 1015, 1458, 1020, 1438, 1452, 1021, 1022,
     1453, 1454, 1023, 1462, 1455, 1490, 1463, 1815, 1468, 1505, 1492, 1469,
     1470, 1493, 1494, 1471, 1823, 1495, 1509, 1500, 1521, 1522, 1501, 1502,
     1516, 1852, 1503, 1517]
  , [     1518, 1525, 1526, 1519, 1855, 1527, 1879, 1532, 1884, 1905, 1533, 1534,
     1886, 1900, 1535, 1887, 1901, 1902, 1909, 1910, 1903]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 277,
    maskSum lsU (getMask i) = i + 75 := by decide

theorem M_ok : ∀ i ∈ Finset.range 277,
    maskSum lsU (getMask i) = i + 75 := by
  intro i hi
  have hi' : i < 277 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 75 ≤ n → n ≤ 351 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 75), ?_⟩
  have h := M_ok (n - 75) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 75 ≤ n → n + 75 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 75 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 75 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (75 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 9, 11}`. -/
def D₁ : Finset ℕ := {3, 4, 9, 11}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 127 / 120 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 607 / 120 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base34911
