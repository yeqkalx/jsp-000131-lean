import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 9, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 9, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `305` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·89 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4691012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 9, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 89

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (12, 2), (6, 3), (4, 4), (9, 3), (10, 3),
   (4, 5), (6, 4), (12, 3), (4, 6), (9, 4),
   (6, 5), (10, 4), (4, 7), (12, 4), (6, 6),
   (9, 5), (4, 8), (10, 5), (12, 5), (4, 9),
   (6, 7), (9, 6), (10, 6), (4, 10), (6, 8),
   (12, 6), (4, 11), (9, 7), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 393 + 89 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     126, 153, 150, 154, 127, 169, 151, 155, 266, 178, 157, 171,
     158, 179, 173, 193, 159, 185, 182, 186, 175, 195, 183, 187,
     197, 201, 189, 202, 190, 210, 199, 203, 191, 211, 205, 310,
     206, 217, 214, 218, 207, 233, 215, 219, 330, 242, 221, 235,
     222, 243, 237, 333, 223, 249, 246, 250, 239, 335, 247, 251,
     347, 585, 253, 349]
  , [     254, 350, 371, 365, 255, 351, 377, 374, 378, 367, 402, 375,
     379, 404, 403, 381, 1038, 382, 409, 406, 410, 383, 425, 407,
     411, 633, 434, 413, 427, 414, 435, 429, 449, 415, 441, 438,
     442, 431, 451, 439, 443, 453, 457, 445, 458, 446, 466, 455,
     459, 447, 467, 461, 671, 462, 473, 470, 474, 463, 489, 471,
     475, 713, 498, 477]
  , [     491, 478, 499, 493, 703, 479, 505, 502, 506, 495, 726, 503,
     507, 745, 727, 509, 842, 510, 733, 747, 734, 511, 749, 845,
     735, 761, 758, 762, 751, 847, 759, 763, 859, 1209, 765, 861,
     766, 862, 883, 877, 767, 863, 889, 886, 890, 879, 914, 887,
     891, 916, 915, 893, 1230, 894, 921, 918, 922, 895, 937, 919,
     923, 1266, 946, 925]
  , [     939, 926, 947, 941, 961, 927, 953, 950, 954, 943, 963, 951,
     955, 965, 969, 957, 970, 958, 978, 967, 971, 959, 979, 973,
     1402, 974, 985, 982, 986, 975, 1001, 983, 987, 1406, 1010, 989,
     1003, 990, 1011, 1005, 1435, 991, 1017, 1014, 1018, 1007, 1459, 1015,
     1019, 1439, 1465, 1021, 1466, 1022, 1475, 1463, 1467, 1023, 1481, 1469,
     1482, 1470, 1490, 1479]
  , [     1483, 1471, 1491, 1485, 1695, 1486, 1497, 1494, 1498, 1487, 1513, 1495,
     1499, 1737, 1522, 1501, 1515, 1502, 1523, 1517, 1727, 1503, 1529, 1526,
     1530, 1519, 1750, 1527, 1531, 1769, 1751, 1533, 1866, 1534, 1757, 1771,
     1758, 1535, 1773, 1869, 1759, 1785, 1782, 1786, 1775, 1871, 1783, 1787,
     1883]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 305,
    maskSum lsU (getMask i) = i + 89 := by decide

theorem M_ok : ∀ i ∈ Finset.range 305,
    maskSum lsU (getMask i) = i + 89 := by
  intro i hi
  have hi' : i < 305 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 89 ≤ n → n ≤ 393 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 89), ?_⟩
  have h := M_ok (n - 89) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 89 ≤ n → n + 89 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 89 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 89 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (89 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4691012
