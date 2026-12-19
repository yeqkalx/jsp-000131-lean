import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `261` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·73 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791030

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 73

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (7, 3), (3, 6), (9, 3),
   (30, 2), (10, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (10, 4), (7, 5), (3, 9), (30, 3),
   (3, 10), (9, 5), (10, 5), (7, 6), (3, 11),
   (3, 12), (9, 6), (30, 4), (7, 7), (10, 6),
   (3, 13), (3, 14), (9, 7), (7, 8), (10, 7),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 333 + 73 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     102, 114, 108, 103, 115, 109, 117, 157, 256, 110, 118, 158,
     111, 119, 159, 125, 177, 260, 197, 126, 178, 172, 127, 179,
     173, 181, 211, 205, 174, 182, 277, 175, 183, 224, 189, 215,
     225, 221, 190, 285, 226, 191, 228, 227, 223, 229, 241, 293,
     305, 230, 242, 236, 231, 243, 237, 245, 301, 309, 238, 246,
     302, 239, 247, 303]
  , [     253, 352, 317, 343, 254, 349, 318, 255, 354, 319, 356, 355,
     351, 357, 369, 405, 1078, 358, 370, 364, 359, 371, 365, 373,
     413, 768, 366, 374, 414, 367, 375, 415, 381, 433, 772, 453,
     382, 434, 428, 383, 435, 429, 437, 467, 461, 430, 438, 789,
     431, 439, 480, 445, 471, 481, 477, 446, 797, 482, 447, 484,
     483, 479, 485, 497]
  , [     805, 817, 486, 498, 492, 487, 499, 493, 501, 813, 821, 494,
     502, 814, 495, 503, 815, 509, 864, 829, 855, 510, 861, 830,
     511, 866, 831, 868, 867, 863, 869, 881, 917, 1263, 870, 882,
     876, 871, 883, 877, 885, 925, 1342, 878, 886, 926, 879, 887,
     927, 893, 945, 1429, 965, 894, 946, 940, 895, 947, 941, 949,
     979, 973, 942, 950]
  , [     1438, 943, 951, 992, 957, 983, 993, 989, 958, 1458, 994, 959,
     996, 995, 991, 997, 1009, 1454, 1462, 998, 1010, 1004, 999, 1011,
     1005, 1013, 1501, 1470, 1006, 1014, 1471, 1007, 1015, 1503, 1021, 1521,
     1829, 1841, 1022, 1522, 1516, 1023, 1523, 1517, 1525, 1837, 1845, 1518,
     1526, 1838, 1519, 1527, 1839, 1533, 1888, 1853, 1879, 1534, 1885, 1854,
     1535, 1890, 1855, 1892]
  , [     1891, 1887, 1893, 1905, 1941]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 261,
    maskSum lsU (getMask i) = i + 73 := by decide

theorem M_ok : ∀ i ∈ Finset.range 261,
    maskSum lsU (getMask i) = i + 73 := by
  intro i hi
  have hi' : i < 261 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 73 ≤ n → n ≤ 333 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791030
