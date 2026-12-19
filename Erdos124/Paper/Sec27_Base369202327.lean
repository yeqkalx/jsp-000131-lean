import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 20, 23, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 20, 23, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `241` entries for the `11` smallest labels of the row; the remaining
`35` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·41 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base369202327

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 20, 23, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 41

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (23, 1), (3, 3), (27, 1), (6, 2), (3, 4),
   (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (23, 1), (3, 3), (27, 1), (6, 2), (3, 4),
   (9, 2), (6, 3), (3, 5), (20, 2), (23, 2),
   (3, 6), (9, 3), (27, 2), (6, 4), (3, 7),
   (3, 8), (9, 4), (6, 5), (20, 3), (23, 3),
   (3, 9), (27, 3), (6, 6), (3, 10), (9, 5),
   (20, 4), (3, 11), (23, 4), (6, 7), (3, 12),
   (9, 6), (27, 4), (3, 13), (6, 8), (20, 5),
   (3, 14), (9, 7), (23, 5), (6, 9), (3, 15),
   (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 281 + 41 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 70, 48, 30, 71, 49, 31, 77, 50, 47, 78, 51,
     82, 79, 53, 83, 193, 54, 85, 194, 55, 86, 195, 61,
     87, 197, 62, 93, 198, 63, 94, 199, 113, 95, 205, 114,
     111, 206, 115, 210, 207, 117, 211, 333, 118, 213, 334, 119,
     214, 335, 125, 215, 449, 126, 221, 450, 127, 222, 451, 241,
     223, 453, 242, 239]
  , [     454, 243, 350, 455, 245, 351, 461, 246, 367, 462, 247, 466,
     463, 253, 467, 581, 254, 469, 582, 255, 470, 583, 381, 471,
     589, 382, 477, 590, 383, 478, 591, 497, 479, 705, 498, 495,
     706, 499, 598, 707, 501, 599, 709, 502, 605, 710, 503, 606,
     711, 509, 607, 717, 510, 623, 718, 511, 722, 719, 629, 723,
     845, 630, 725, 846]
  , [     631, 726, 847, 637, 727, 961, 638, 733, 962, 639, 734, 963,
     753, 735, 965, 754, 751, 966, 755, 862, 967, 757, 863, 973,
     758, 879, 974, 759, 978, 975, 765, 979, 1605, 766, 981, 1606,
     767, 982, 1607, 893, 983, 1613, 894, 989, 1614, 895, 990, 1615,
     1009, 991, 1729, 1010, 1007, 1730, 1011, 1622, 1731, 1013, 1623, 1733,
     1014, 1629, 1734, 1015]
  , [     1630, 1735, 1021, 1631, 1741, 1022, 1647, 1742, 1023, 1746, 1743, 1653,
     1747, 1869, 1654, 1749, 1870, 1655, 1750, 1871, 1661, 1751, 1985, 1662,
     1757, 1986, 1663, 1758, 1987, 1777, 1759, 1989, 1778, 1775, 1990, 1779,
     1886, 1991, 1781, 1887, 1997, 1782, 1903, 1998, 1783, 2002, 1999, 1789,
     2003]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 241,
    maskSum lsU (getMask i) = i + 41 := by decide

theorem M_ok : ∀ i ∈ Finset.range 241,
    maskSum lsU (getMask i) = i + 41 := by
  intro i hi
  have hi' : i < 241 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 41 ≤ n → n ≤ 281 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 41), ?_⟩
  have h := M_ok (n - 41) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 41 ≤ n → n + 41 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 41 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 41 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (41 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base369202327
