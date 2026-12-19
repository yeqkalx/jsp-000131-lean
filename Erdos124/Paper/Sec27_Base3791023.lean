import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `252` entries for the `11` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·74 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791023

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 74

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (7, 3), (23, 2), (3, 6),
   (9, 3), (10, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (10, 4), (23, 3), (7, 5), (3, 9),
   (3, 10), (9, 5), (10, 5), (7, 6), (3, 11),
   (23, 4), (3, 12), (9, 6), (7, 7), (10, 6),
   (3, 13), (3, 14), (9, 7), (7, 8), (23, 5),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 325 + 74 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     142, 110, 118, 143, 111, 119, 157, 125, 163, 194, 158, 126,
     195, 159, 127, 178, 172, 167, 179, 173, 181, 199, 211, 174,
     182, 224, 175, 183, 214, 189, 207, 215, 226, 190, 228, 227,
     191, 222, 241, 292, 223, 230, 242, 236, 231, 243, 237, 245,
     300, 295, 238, 246, 309, 239, 247, 302, 253, 352, 303, 311,
     254, 317, 335, 255]
  , [     354, 318, 356, 355, 319, 350, 369, 1077, 351, 358, 370, 364,
     359, 371, 365, 373, 1085, 398, 366, 374, 399, 367, 375, 413,
     381, 419, 450, 414, 382, 451, 415, 383, 434, 428, 423, 435,
     429, 437, 455, 467, 430, 438, 480, 431, 439, 470, 445, 463,
     471, 482, 446, 484, 483, 447, 478, 497, 804, 479, 486, 498,
     492, 487, 499, 493]
  , [     501, 812, 807, 494, 502, 821, 495, 503, 814, 509, 864, 815,
     823, 510, 829, 847, 511, 866, 830, 868, 867, 831, 862, 881,
     1333, 863, 870, 882, 876, 871, 883, 877, 885, 1341, 910, 878,
     886, 911, 879, 887, 925, 893, 931, 962, 926, 894, 963, 927,
     895, 946, 940, 935, 947, 941, 949, 967, 979, 942, 950, 992,
     943, 951, 982, 957]
  , [     975, 983, 994, 958, 996, 995, 959, 990, 1009, 1461, 991, 998,
     1010, 1004, 999, 1011, 1005, 1013, 1469, 1487, 1006, 1014, 1470, 1007,
     1015, 1471, 1021, 1521, 1828, 1503, 1022, 1522, 1516, 1023, 1523, 1517,
     1525, 1836, 1831, 1518, 1526, 1845, 1519, 1527, 1838, 1533, 1888, 1839,
     1847, 1534, 1853, 1871, 1535, 1890, 1854, 1892, 1891, 1855, 1886, 1905]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 252,
    maskSum lsU (getMask i) = i + 74 := by decide

theorem M_ok : ∀ i ∈ Finset.range 252,
    maskSum lsU (getMask i) = i + 74 := by
  intro i hi
  have hi' : i < 252 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 74 ≤ n → n ≤ 325 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 74), ?_⟩
  have h := M_ok (n - 74) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 74 ≤ n → n + 74 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 74 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 74 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (74 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791023
