import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `245` entries for the `11` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·74 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791016

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 74

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (9, 3), (10, 3), (3, 7), (7, 4), (16, 3),
   (3, 8), (9, 4), (10, 4), (7, 5), (3, 9),
   (3, 10), (9, 5), (16, 4), (10, 5), (7, 6),
   (3, 11), (3, 12), (9, 6), (7, 7), (10, 6),
   (16, 5), (3, 13), (3, 14), (9, 7), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 318 + 74 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     125, 150, 192, 143, 126, 193, 157, 127, 178, 172, 158, 179,
     173, 159, 197, 209, 174, 182, 198, 175, 183, 199, 189, 205,
     213, 226, 190, 206, 214, 191, 207, 215, 270, 221, 230, 242,
     236, 222, 243, 237, 223, 300, 286, 238, 246, 287, 239, 247,
     302, 253, 326, 303, 311, 254, 317, 333, 255, 354, 318, 334,
     342, 319, 335, 343]
  , [     1055, 349, 358, 370, 364, 350, 371, 365, 351, 402, 396, 366,
     374, 397, 367, 375, 1087, 381, 406, 448, 399, 382, 449, 413,
     383, 434, 428, 414, 435, 429, 415, 453, 465, 430, 438, 454,
     431, 439, 455, 445, 461, 469, 482, 446, 462, 470, 447, 463,
     471, 782, 477, 486, 498, 492, 478, 499, 493, 479, 812, 798,
     494, 502, 799, 495]
  , [     503, 814, 509, 838, 815, 823, 510, 829, 845, 511, 866, 830,
     846, 854, 831, 847, 855, 1311, 861, 870, 882, 876, 862, 883,
     877, 863, 914, 908, 878, 886, 909, 879, 887, 1343, 893, 918,
     960, 911, 894, 961, 925, 895, 946, 940, 926, 947, 941, 927,
     965, 977, 942, 950, 966, 943, 951, 967, 957, 973, 981, 994,
     958, 974, 982, 959]
  , [     975, 983, 1439, 989, 998, 1010, 1004, 990, 1011, 1005, 991, 1469,
     1485, 1006, 1014, 1470, 1007, 1015, 1471, 1021, 1495, 1806, 1501, 1022,
     1522, 1516, 1023, 1523, 1517, 1503, 1836, 1822, 1518, 1526, 1823, 1519,
     1527, 1838, 1533, 1862, 1839, 1847, 1534, 1853, 1869, 1535, 1890, 1854,
     1870, 1878, 1855, 1871, 1879]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 245,
    maskSum lsU (getMask i) = i + 74 := by decide

theorem M_ok : ∀ i ∈ Finset.range 245,
    maskSum lsU (getMask i) = i + 74 := by
  intro i hi
  have hi' : i < 245 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 74 ≤ n → n ≤ 318 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791016
