import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 23, 29, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 23, 29, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `235` entries for the `11` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·50 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base369232930

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 23, 29, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 50

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (29, 1), (30, 1), (6, 2), (3, 4),
   (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (23, 1),
   (3, 3), (29, 1), (30, 1), (6, 2), (3, 4),
   (9, 2), (6, 3), (3, 5), (23, 2), (3, 6),
   (9, 3), (29, 2), (30, 2), (6, 4), (3, 7),
   (3, 8), (9, 4), (6, 5), (23, 3), (3, 9),
   (29, 3), (30, 3), (6, 6), (3, 10), (9, 5),
   (3, 11), (23, 4), (6, 7), (3, 12), (9, 6),
   (29, 4), (30, 4), (3, 13), (6, 8), (3, 14),
   (9, 7), (23, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 284 + 50 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     31, 46, 80, 49, 47, 81, 50, 143, 82, 51, 161, 83,
     53, 162, 85, 54, 163, 86, 55, 165, 87, 61, 166, 93,
     62, 167, 94, 63, 173, 95, 110, 174, 113, 111, 175, 114,
     178, 302, 115, 179, 303, 117, 181, 399, 118, 182, 417, 119,
     183, 418, 125, 189, 419, 126, 190, 421, 127, 191, 422, 223,
     238, 423, 241, 239]
  , [     429, 242, 366, 430, 243, 367, 431, 245, 434, 550, 246, 435,
     551, 247, 437, 557, 253, 438, 558, 254, 439, 559, 255, 445,
     655, 382, 446, 673, 383, 447, 674, 479, 494, 675, 497, 495,
     677, 498, 573, 678, 499, 574, 679, 501, 575, 685, 502, 622,
     686, 503, 623, 687, 509, 690, 814, 510, 691, 815, 511, 693,
     911, 630, 694, 929]
  , [     631, 695, 930, 637, 701, 931, 638, 702, 933, 639, 703, 934,
     735, 750, 935, 753, 751, 941, 754, 878, 942, 755, 879, 943,
     757, 946, 1574, 758, 947, 1575, 759, 949, 1581, 765, 950, 1582,
     766, 951, 1583, 767, 957, 1679, 894, 958, 1697, 895, 959, 1698,
     991, 1006, 1699, 1009, 1007, 1701, 1010, 1597, 1702, 1011, 1598, 1703,
     1013, 1599, 1709, 1014]
  , [     1646, 1710, 1015, 1647, 1711, 1021, 1714, 1838, 1022, 1715, 1839, 1023,
     1717, 1935, 1654, 1718, 1953, 1655, 1719, 1954, 1661, 1725, 1955, 1662,
     1726, 1957, 1663, 1727, 1958, 1759, 1774, 1959, 1777, 1775, 1965, 1778,
     1902, 1966, 1779, 1903, 1967, 1781, 1970]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 235,
    maskSum lsU (getMask i) = i + 50 := by decide

theorem M_ok : ∀ i ∈ Finset.range 235,
    maskSum lsU (getMask i) = i + 50 := by
  intro i hi
  have hi' : i < 235 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 50 ≤ n → n ≤ 284 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 50), ?_⟩
  have h := M_ok (n - 50) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 50 ≤ n → n + 50 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 50 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 50 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (50 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base369232930
