import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 19, 22, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 19, 22, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `240` entries for the `11` smallest labels of the row; the remaining
`35` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·39 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base369192224

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 19, 22, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 39

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (22, 1), (24, 1), (3, 3), (6, 2), (3, 4),
   (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (22, 1), (24, 1), (3, 3), (6, 2), (3, 4),
   (9, 2), (6, 3), (3, 5), (19, 2), (22, 2),
   (24, 2), (3, 6), (9, 3), (6, 4), (3, 7),
   (3, 8), (9, 4), (19, 3), (6, 5), (22, 3),
   (24, 3), (3, 9), (6, 6), (3, 10), (9, 5),
   (19, 4), (3, 11), (22, 4), (6, 7), (24, 4),
   (3, 12), (9, 6), (3, 13), (6, 8), (19, 5),
   (3, 14), (9, 7), (22, 5), (24, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 278 + 39 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     70, 29, 48, 71, 30, 49, 77, 31, 50, 78, 47, 51,
     79, 83, 53, 143, 85, 54, 194, 86, 55, 195, 87, 61,
     197, 93, 62, 198, 94, 63, 199, 95, 114, 205, 111, 115,
     206, 175, 117, 207, 211, 118, 333, 213, 119, 334, 214, 125,
     335, 215, 126, 399, 221, 127, 450, 222, 191, 451, 223, 242,
     453, 239, 243, 454]
  , [     350, 245, 455, 351, 246, 461, 367, 247, 462, 431, 253, 463,
     467, 254, 581, 469, 255, 582, 470, 381, 583, 471, 382, 589,
     477, 383, 590, 478, 447, 591, 479, 498, 655, 495, 499, 706,
     598, 501, 707, 599, 502, 709, 605, 503, 710, 606, 509, 711,
     607, 510, 717, 623, 511, 718, 687, 629, 719, 723, 630, 845,
     725, 631, 846, 726]
  , [     637, 847, 727, 638, 911, 733, 639, 962, 734, 703, 963, 735,
     754, 965, 751, 755, 966, 862, 757, 967, 863, 758, 973, 879,
     759, 974, 943, 765, 975, 979, 766, 1605, 981, 767, 1606, 982,
     893, 1607, 983, 894, 1613, 989, 895, 1614, 990, 959, 1615, 991,
     1010, 1679, 1007, 1011, 1730, 1622, 1013, 1731, 1623, 1014, 1733, 1629,
     1015, 1734, 1630, 1021]
  , [     1735, 1631, 1022, 1741, 1647, 1023, 1742, 1711, 1653, 1743, 1747, 1654,
     1869, 1749, 1655, 1870, 1750, 1661, 1871, 1751, 1662, 1935, 1757, 1663,
     1986, 1758, 1727, 1987, 1759, 1778, 1989, 1775, 1779, 1990, 1886, 1781,
     1991, 1887, 1782, 1997, 1903, 1783, 1998, 1967, 1789, 1999, 2003, 1790]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 240,
    maskSum lsU (getMask i) = i + 39 := by decide

theorem M_ok : ∀ i ∈ Finset.range 240,
    maskSum lsU (getMask i) = i + 39 := by
  intro i hi
  have hi' : i < 240 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 39 ≤ n → n ≤ 278 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 39), ?_⟩
  have h := M_ok (n - 39) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 39 ≤ n → n + 39 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 39 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 39 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (39 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base369192224
