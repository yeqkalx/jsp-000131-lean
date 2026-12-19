import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `273` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·180 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36813

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 180

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (13, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (13, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (13, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (13, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (6, 4),
   (3, 7), (13, 3), (8, 4), (3, 8), (6, 5),
   (3, 9), (13, 4), (8, 5), (6, 6), (3, 10),
   (3, 11), (8, 6), (6, 7), (13, 5), (3, 12),
   (3, 13), (6, 8), (8, 7), (3, 14), (13, 6),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 452 + 180 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     382, 414, 528, 383, 415, 432, 422, 426, 433, 423, 427, 434,
     429, 436, 435, 430, 437, 441, 431, 438, 442, 461, 439, 443,
     462, 445, 473, 463, 446, 474, 550, 447, 475, 551, 477, 562,
     484, 478, 563, 485, 479, 496, 486, 490, 497, 487, 491, 498,
     493, 500, 499, 494, 501, 505, 495, 502, 506, 1044, 503, 507,
     612, 509, 643, 613]
  , [     510, 624, 614, 511, 625, 615, 619, 626, 621, 628, 627, 622,
     629, 633, 623, 630, 634, 666, 631, 635, 667, 637, 669, 775,
     638, 670, 781, 639, 671, 688, 678, 682, 689, 679, 683, 690,
     685, 692, 691, 686, 693, 697, 687, 694, 698, 717, 695, 699,
     718, 701, 729, 719, 702, 730, 820, 703, 731, 821, 733, 815,
     740, 734, 845, 741]
  , [     735, 752, 742, 746, 753, 743, 747, 754, 749, 756, 755, 750,
     757, 761, 751, 758, 762, 863, 759, 763, 874, 765, 871, 875,
     766, 877, 884, 767, 878, 885, 889, 879, 886, 890, 922, 887,
     891, 923, 893, 925, 1333, 894, 926, 1252, 895, 927, 944, 934,
     938, 945, 935, 939, 946, 941, 948, 947, 942, 949, 953, 943,
     950, 954, 973, 951]
  , [     955, 974, 957, 985, 975, 958, 986, 1278, 959, 987, 1279, 989,
     1397, 996, 990, 1398, 997, 991, 1008, 998, 1002, 1009, 999, 1003,
     1010, 1005, 1012, 1011, 1006, 1013, 1017, 1007, 1014, 1018, 1451, 1015,
     1019, 1460, 1021, 1454, 1461, 1022, 1455, 1462, 1023, 1485, 1463, 1467,
     1486, 1469, 1497, 1487, 1470, 1498, 1574, 1471, 1499, 1575, 1501, 1586,
     1508, 1502, 1587, 1509]
  , [     1503, 1520, 1510, 1514, 1521, 1511, 1515, 1522, 1517, 1524, 1523, 1518,
     1525, 1529, 1519, 1526, 1530]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 273,
    maskSum lsU (getMask i) = i + 180 := by decide

theorem M_ok : ∀ i ∈ Finset.range 273,
    maskSum lsU (getMask i) = i + 180 := by
  intro i hi
  have hi' : i < 273 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 180 ≤ n → n ≤ 452 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 180), ?_⟩
  have h := M_ok (n - 180) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 180 ≤ n → n + 180 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 180 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 180 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (180 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36813
