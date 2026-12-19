import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 20, 21, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 20, 21, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `235` entries for the `11` smallest labels of the row; the remaining
`35` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·41 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base369202123

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 20, 21, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 41

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (21, 1), (23, 1), (3, 3), (6, 2), (3, 4),
   (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (21, 1), (23, 1), (3, 3), (6, 2), (3, 4),
   (9, 2), (6, 3), (3, 5), (20, 2), (21, 2),
   (23, 2), (3, 6), (9, 3), (6, 4), (3, 7),
   (3, 8), (9, 4), (6, 5), (20, 3), (21, 3),
   (23, 3), (3, 9), (6, 6), (3, 10), (9, 5),
   (20, 4), (3, 11), (21, 4), (23, 4), (6, 7),
   (3, 12), (9, 6), (3, 13), (6, 8), (20, 5),
   (21, 5), (3, 14), (9, 7), (23, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 275 + 41 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 45, 80, 30, 46, 81, 31, 47, 82, 51, 142, 83,
     53, 143, 85, 54, 163, 86, 55, 165, 87, 61, 166, 93,
     62, 167, 94, 63, 173, 95, 111, 174, 115, 159, 175, 117,
     179, 301, 118, 181, 302, 119, 182, 303, 125, 183, 398, 126,
     189, 399, 127, 190, 419, 222, 191, 421, 223, 239, 422, 243,
     318, 423, 245, 319]
  , [     429, 246, 367, 430, 247, 415, 431, 253, 435, 549, 254, 437,
     550, 255, 438, 551, 381, 439, 557, 382, 445, 558, 383, 446,
     559, 478, 447, 654, 479, 495, 655, 499, 566, 675, 501, 567,
     677, 502, 573, 678, 503, 574, 679, 509, 575, 685, 510, 623,
     686, 511, 671, 687, 629, 691, 813, 630, 693, 814, 631, 694,
     815, 637, 695, 910]
  , [     638, 701, 911, 639, 702, 931, 734, 703, 933, 735, 751, 934,
     755, 830, 935, 757, 831, 941, 758, 879, 942, 759, 927, 943,
     765, 947, 1573, 766, 949, 1574, 767, 950, 1575, 893, 951, 1581,
     894, 957, 1582, 895, 958, 1583, 990, 959, 1678, 991, 1007, 1679,
     1011, 1590, 1699, 1013, 1591, 1701, 1014, 1597, 1702, 1015, 1598, 1703,
     1021, 1599, 1709, 1022]
  , [     1647, 1710, 1023, 1695, 1711, 1653, 1715, 1837, 1654, 1717, 1838, 1655,
     1718, 1839, 1661, 1719, 1934, 1662, 1725, 1935, 1663, 1726, 1955, 1758,
     1727, 1957, 1759, 1775, 1958, 1779, 1854, 1959, 1781, 1855, 1965, 1782,
     1903, 1966, 1783, 1951, 1967, 1789, 1971]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 235,
    maskSum lsU (getMask i) = i + 41 := by decide

theorem M_ok : ∀ i ∈ Finset.range 235,
    maskSum lsU (getMask i) = i + 41 := by
  intro i hi
  have hi' : i < 235 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 41 ≤ n → n ≤ 275 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base369202123
