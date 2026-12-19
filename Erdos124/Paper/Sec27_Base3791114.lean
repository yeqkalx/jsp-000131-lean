import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `233` entries for the `11` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·90 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 90

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (14, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (14, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (14, 2), (3, 5), (7, 3), (3, 6),
   (9, 3), (11, 3), (3, 7), (7, 4), (14, 3),
   (3, 8), (9, 4), (11, 4), (7, 5), (3, 9),
   (14, 4), (3, 10), (9, 5), (7, 6), (11, 5),
   (3, 11), (3, 12), (9, 6), (14, 5), (7, 7),
   (3, 13), (11, 6), (3, 14), (9, 7), (7, 8),
   (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 322 + 90 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     182, 175, 188, 183, 204, 189, 212, 205, 289, 190, 227, 206,
     191, 214, 207, 220, 215, 293, 221, 231, 244, 237, 222, 245,
     295, 223, 301, 246, 239, 252, 247, 1024, 253, 303, 316, 311,
     254, 317, 340, 255, 384, 318, 355, 334, 319, 342, 335, 348,
     343, 388, 349, 359, 372, 365, 350, 373, 390, 351, 396, 374,
     367, 380, 375, 405]
  , [     381, 398, 421, 406, 382, 412, 407, 383, 413, 423, 436, 429,
     414, 437, 464, 415, 1152, 438, 431, 444, 439, 460, 445, 468,
     461, 801, 446, 483, 462, 447, 470, 463, 476, 471, 805, 477,
     487, 500, 493, 478, 501, 807, 479, 813, 502, 495, 508, 503,
     1181, 509, 815, 828, 823, 510, 829, 852, 511, 896, 830, 867,
     846, 831, 854, 847]
  , [     860, 855, 900, 861, 871, 884, 877, 862, 885, 902, 863, 908,
     886, 879, 892, 887, 917, 893, 910, 933, 918, 894, 924, 919,
     895, 925, 935, 948, 941, 926, 949, 976, 927, 1408, 950, 943,
     956, 951, 972, 957, 980, 973, 1412, 958, 995, 974, 959, 982,
     975, 988, 983, 1420, 989, 999, 1012, 1005, 990, 1013, 1422, 991,
     1430, 1014, 1007, 1020]
  , [     1015, 1437, 1021, 1460, 1453, 1438, 1022, 1488, 1439, 1023, 1462, 1455,
     1468, 1463, 1484, 1469, 1492, 1485, 1825, 1470, 1507, 1486, 1471, 1494,
     1487, 1500, 1495, 1829, 1501, 1511, 1524, 1517, 1502, 1525, 1831, 1503,
     1837, 1526, 1519, 1532, 1527]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 233,
    maskSum lsU (getMask i) = i + 90 := by decide

theorem M_ok : ∀ i ∈ Finset.range 233,
    maskSum lsU (getMask i) = i + 90 := by
  intro i hi
  have hi' : i < 233 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 90 ≤ n → n ≤ 322 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 90), ?_⟩
  have h := M_ok (n - 90) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 90 ≤ n → n + 90 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 90 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 90 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (90 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791114
