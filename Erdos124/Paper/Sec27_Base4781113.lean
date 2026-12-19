import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 11, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 11, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `271` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·128 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781113

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 11, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 128

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (11, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (11, 2),
   (13, 2), (4, 4), (7, 3), (8, 3), (4, 5),
   (11, 3), (13, 3), (7, 4), (4, 6), (8, 4),
   (11, 4), (4, 7), (7, 5), (13, 4), (8, 5),
   (4, 8), (7, 6), (11, 5), (4, 9), (8, 6),
   (13, 5), (7, 7), (4, 10), (11, 6), (8, 7),
   (4, 11), (13, 6), (7, 8)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 398 + 128 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     198, 224, 209, 202, 199, 210, 212, 203, 205, 211, 213, 206,
     227, 214, 240, 207, 218, 215, 241, 234, 219, 221, 244, 235,
     222, 243, 245, 238, 223, 246, 399, 239, 250, 247, 426, 411,
     251, 253, 427, 414, 254, 437, 430, 415, 255, 573, 431, 442,
     439, 448, 580, 443, 445, 449, 581, 446, 450, 452, 608, 447,
     451, 453, 464, 596]
  , [     454, 480, 465, 458, 455, 466, 468, 459, 461, 467, 469, 462,
     483, 470, 496, 463, 474, 471, 497, 490, 475, 477, 500, 491,
     478, 499, 501, 494, 479, 502, 637, 495, 506, 503, 693, 686,
     507, 509, 1093, 687, 510, 695, 704, 1105, 511, 701, 705, 1108,
     702, 706, 708, 1109, 703, 707, 709, 720, 1103, 710, 736, 721,
     714, 711, 722, 724]
  , [     715, 717, 723, 725, 718, 739, 726, 752, 719, 730, 727, 753,
     746, 731, 733, 756, 747, 734, 755, 757, 750, 735, 758, 911,
     751, 762, 759, 938, 923, 763, 765, 939, 926, 766, 949, 942,
     927, 767, 1221, 943, 954, 951, 960, 1233, 955, 957, 961, 1236,
     958, 962, 964, 1237, 959, 963, 965, 976, 1231, 966, 992, 977,
     970, 967, 978, 980]
  , [     971, 973, 979, 981, 974, 995, 982, 1008, 975, 986, 983, 1009,
     1002, 987, 989, 1012, 1003, 990, 1011, 1013, 1006, 991, 1014, 1455,
     1007, 1018, 1015, 1604, 1467, 1019, 1021, 1605, 1470, 1022, 1476, 1632,
     1471, 1023, 1477, 1488, 1620, 1478, 1504, 1489, 1482, 1479, 1490, 1492,
     1483, 1485, 1491, 1493, 1486, 1507, 1494, 1520, 1487, 1498, 1495, 1521,
     1514, 1499, 1501, 1524]
  , [     1515, 1502, 1523, 1525, 1518, 1503, 1526, 1661, 1519, 1530, 1527, 1717,
     1710, 1531, 1533]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 271,
    maskSum lsU (getMask i) = i + 128 := by decide

theorem M_ok : ∀ i ∈ Finset.range 271,
    maskSum lsU (getMask i) = i + 128 := by
  intro i hi
  have hi' : i < 271 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 128 ≤ n → n ≤ 398 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 128), ?_⟩
  have h := M_ok (n - 128) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 128 ≤ n → n + 128 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 128 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 128 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (128 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781113
