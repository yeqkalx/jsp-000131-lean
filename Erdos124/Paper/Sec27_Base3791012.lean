import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `243` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·73 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 73

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (12, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (12, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (12, 2), (3, 5), (7, 3), (3, 6),
   (9, 3), (10, 3), (12, 3), (3, 7), (7, 4),
   (3, 8), (9, 4), (10, 4), (7, 5), (3, 9),
   (12, 4), (3, 10), (9, 5), (10, 5), (7, 6),
   (3, 11), (12, 5), (3, 12), (9, 6), (7, 7),
   (10, 6), (3, 13), (12, 6), (3, 14), (9, 7),
   (7, 8), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 315 + 73 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     165, 126, 150, 192, 127, 151, 172, 157, 179, 173, 181, 158,
     196, 174, 159, 197, 175, 183, 225, 189, 210, 204, 199, 190,
     205, 213, 191, 229, 206, 214, 277, 207, 215, 236, 221, 243,
     237, 245, 222, 285, 238, 223, 309, 239, 247, 302, 253, 325,
     303, 311, 254, 317, 338, 255, 327, 318, 333, 341, 319, 357,
     334, 342, 1054, 335]
  , [     343, 364, 349, 371, 365, 373, 350, 1106, 366, 351, 402, 367,
     375, 403, 381, 405, 1110, 421, 382, 406, 448, 383, 407, 428,
     413, 435, 429, 437, 414, 452, 430, 415, 453, 431, 439, 481,
     445, 466, 460, 455, 446, 461, 469, 447, 485, 462, 470, 789,
     463, 471, 492, 477, 499, 493, 501, 478, 797, 494, 479, 821,
     495, 503, 814, 509]
  , [     837, 815, 823, 510, 829, 850, 511, 839, 830, 845, 853, 831,
     869, 846, 854, 1263, 847, 855, 876, 861, 883, 877, 885, 862,
     1362, 878, 863, 914, 879, 887, 915, 893, 917, 1366, 933, 894,
     918, 960, 895, 919, 940, 925, 947, 941, 949, 926, 964, 942,
     927, 965, 943, 951, 993, 957, 978, 972, 967, 958, 973, 981,
     959, 997, 974, 982]
  , [     1438, 975, 983, 1004, 989, 1011, 1005, 1013, 990, 1490, 1006, 991,
     1470, 1007, 1015, 1471, 1021, 1486, 1494, 1813, 1022, 1495, 1516, 1023,
     1523, 1517, 1525, 1502, 1821, 1518, 1503, 1845, 1519, 1527, 1838, 1533,
     1861, 1839, 1847, 1534, 1853, 1874, 1535, 1863, 1854, 1869, 1877, 1855,
     1893, 1870, 1878]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 243,
    maskSum lsU (getMask i) = i + 73 := by decide

theorem M_ok : ∀ i ∈ Finset.range 243,
    maskSum lsU (getMask i) = i + 73 := by
  intro i hi
  have hi' : i < 243 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 73 ≤ n → n ≤ 315 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 73), ?_⟩
  have h := M_ok (n - 73) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 73 ≤ n → n + 73 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 73 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 73 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (73 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791012
