import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `259` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·136 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 136

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (7, 4), (16, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (13, 4),
   (3, 10), (16, 4), (7, 6), (3, 11), (12, 5),
   (13, 5), (3, 12), (7, 7), (16, 5), (3, 13),
   (12, 6), (3, 14), (13, 6), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 394 + 136 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     255, 342, 318, 335, 343, 319, 348, 347, 370, 349, 363, 371,
     365, 350, 402, 396, 351, 374, 397, 367, 375, 448, 380, 379,
     449, 381, 407, 519, 412, 382, 434, 413, 383, 435, 429, 414,
     457, 454, 415, 438, 455, 431, 439, 459, 444, 443, 469, 445,
     557, 462, 470, 446, 463, 471, 447, 476, 475, 498, 477, 491,
     499, 493, 478, 590]
  , [     598, 479, 502, 599, 495, 503, 603, 508, 507, 619, 509, 621,
     606, 658, 510, 607, 630, 511, 623, 631, 704, 636, 635, 705,
     637, 663, 1086, 668, 638, 690, 669, 639, 691, 685, 670, 713,
     710, 671, 694, 711, 687, 695, 715, 700, 699, 725, 701, 779,
     718, 726, 702, 719, 727, 703, 732, 731, 754, 733, 747, 755,
     749, 734, 797, 811]
  , [     735, 758, 798, 751, 759, 799, 764, 763, 815, 765, 843, 828,
     827, 766, 829, 1244, 767, 854, 830, 847, 855, 831, 860, 859,
     882, 861, 875, 883, 877, 862, 914, 908, 863, 886, 909, 879,
     887, 960, 892, 891, 961, 893, 919, 1342, 924, 894, 946, 925,
     895, 947, 941, 926, 969, 966, 927, 950, 967, 943, 951, 971,
     956, 955, 981, 957]
  , [     1403, 974, 982, 958, 975, 983, 959, 988, 987, 1010, 989, 1003,
     1011, 1005, 990, 1439, 1462, 991, 1014, 1463, 1007, 1015, 1467, 1020,
     1019, 1581, 1021, 1494, 1470, 1487, 1022, 1471, 1500, 1023, 1522, 1501,
     1515, 1523, 1517, 1502, 1614, 1622, 1503, 1526, 1623, 1519, 1527, 1627,
     1532, 1531, 1643, 1533, 1645, 1630, 1682, 1534, 1631, 1654, 1535, 1647,
     1655, 1728, 1660, 1659]
  , [     1729, 1661, 1687]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 259,
    maskSum lsU (getMask i) = i + 136 := by decide

theorem M_ok : ∀ i ∈ Finset.range 259,
    maskSum lsU (getMask i) = i + 136 := by
  intro i hi
  have hi' : i < 259 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 136 ≤ n → n ≤ 394 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 136), ?_⟩
  have h := M_ok (n - 136) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 136 ≤ n → n + 136 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 136 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 136 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (136 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121316
