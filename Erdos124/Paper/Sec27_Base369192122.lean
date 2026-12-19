import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 19, 21, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 19, 21, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `237` entries for the `11` smallest labels of the row; the remaining
`35` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·39 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base369192122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 19, 21, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 39

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (21, 1), (22, 1), (3, 3), (6, 2), (3, 4),
   (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (21, 1), (22, 1), (3, 3), (6, 2), (3, 4),
   (9, 2), (6, 3), (3, 5), (19, 2), (21, 2),
   (22, 2), (3, 6), (9, 3), (6, 4), (3, 7),
   (3, 8), (9, 4), (19, 3), (6, 5), (21, 3),
   (22, 3), (3, 9), (6, 6), (3, 10), (9, 5),
   (19, 4), (3, 11), (21, 4), (22, 4), (6, 7),
   (3, 12), (9, 6), (3, 13), (6, 8), (19, 5),
   (21, 5), (3, 14), (9, 7), (22, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 275 + 39 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     39, 29, 80, 45, 30, 81, 46, 31, 82, 47, 51, 83,
     142, 53, 85, 143, 54, 86, 163, 55, 87, 165, 61, 93,
     166, 62, 94, 167, 63, 95, 173, 111, 115, 174, 159, 117,
     175, 179, 118, 301, 181, 119, 302, 182, 125, 303, 183, 126,
     398, 189, 127, 399, 190, 222, 419, 191, 223, 421, 239, 243,
     422, 318, 245, 423]
  , [     319, 246, 429, 367, 247, 430, 415, 253, 431, 435, 254, 549,
     437, 255, 550, 438, 381, 551, 439, 382, 557, 445, 383, 558,
     446, 478, 559, 447, 479, 654, 495, 499, 655, 566, 501, 675,
     567, 502, 677, 573, 503, 678, 574, 509, 679, 575, 510, 685,
     623, 511, 686, 671, 629, 687, 691, 630, 813, 693, 631, 814,
     694, 637, 815, 695]
  , [     638, 910, 701, 639, 911, 702, 734, 931, 703, 735, 933, 751,
     755, 934, 830, 757, 935, 831, 758, 941, 879, 759, 942, 927,
     765, 943, 947, 766, 1573, 949, 767, 1574, 950, 893, 1575, 951,
     894, 1581, 957, 895, 1582, 958, 990, 1583, 959, 991, 1678, 1007,
     1011, 1679, 1590, 1013, 1699, 1591, 1014, 1701, 1597, 1015, 1702, 1598,
     1021, 1703, 1599, 1022]
  , [     1709, 1647, 1023, 1710, 1695, 1653, 1711, 1715, 1654, 1837, 1717, 1655,
     1838, 1718, 1661, 1839, 1719, 1662, 1934, 1725, 1663, 1935, 1726, 1758,
     1955, 1727, 1759, 1957, 1775, 1779, 1958, 1854, 1781, 1959, 1855, 1782,
     1965, 1903, 1783, 1966, 1951, 1789, 1967, 1971, 1790]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 237,
    maskSum lsU (getMask i) = i + 39 := by decide

theorem M_ok : ∀ i ∈ Finset.range 237,
    maskSum lsU (getMask i) = i + 39 := by
  intro i hi
  have hi' : i < 237 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 39 ≤ n → n ≤ 275 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base369192122
