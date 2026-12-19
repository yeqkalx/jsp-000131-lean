import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 12, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 12, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `237` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·119 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36111224

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 12, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 119

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (12, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (12, 1),
   (24, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (12, 2), (6, 3), (3, 5), (24, 2), (3, 6),
   (6, 4), (11, 3), (12, 3), (3, 7), (3, 8),
   (6, 5), (24, 3), (11, 4), (3, 9), (12, 4),
   (6, 6), (3, 10), (11, 5), (3, 11), (12, 5),
   (6, 7), (24, 4), (3, 12), (3, 13), (6, 8),
   (11, 6), (12, 6), (3, 14), (24, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 355 + 119 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     251, 294, 512, 253, 295, 513, 254, 307, 514, 255, 309, 515,
     302, 310, 517, 303, 311, 518, 315, 343, 519, 317, 355, 531,
     318, 357, 533, 319, 358, 534, 351, 359, 535, 363, 371, 547,
     365, 373, 549, 366, 374, 550, 367, 375, 551, 379, 437, 563,
     381, 438, 565, 382, 439, 566, 383, 471, 567, 445, 483, 599,
     446, 485, 611, 447]
  , [     486, 613, 479, 487, 614, 491, 499, 615, 493, 501, 627, 494,
     502, 629, 495, 503, 630, 507, 623, 631, 509, 635, 693, 510,
     637, 694, 511, 638, 695, 1119, 639, 727, 1131, 701, 739, 1133,
     702, 741, 1134, 703, 742, 1135, 735, 743, 1147, 747, 755, 1149,
     749, 757, 1150, 750, 758, 1151, 751, 759, 1213, 763, 806, 1214,
     765, 807, 1215, 766]
  , [     819, 1247, 767, 821, 1259, 814, 822, 1261, 815, 823, 1262, 827,
     855, 1263, 829, 867, 1275, 830, 869, 1277, 831, 870, 1278, 863,
     871, 1279, 875, 883, 1326, 877, 885, 1327, 878, 886, 1339, 879,
     887, 1341, 891, 949, 1342, 893, 950, 1343, 894, 951, 1375, 895,
     983, 1387, 957, 995, 1389, 958, 997, 1390, 959, 998, 1391, 991,
     999, 1403, 1003, 1011]
  , [     1405, 1005, 1013, 1406, 1006, 1014, 1407, 1007, 1015, 1469, 1019, 1623,
     1470, 1021, 1635, 1471, 1022, 1637, 1503, 1023, 1638, 1515, 1523, 1639,
     1517, 1525, 1651, 1518, 1526, 1653, 1519, 1527, 1654, 1531, 1647, 1655,
     1533, 1659, 1717, 1534, 1661, 1718, 1535, 1662, 1719]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 237,
    maskSum lsU (getMask i) = i + 119 := by decide

theorem M_ok : ∀ i ∈ Finset.range 237,
    maskSum lsU (getMask i) = i + 119 := by
  intro i hi
  have hi' : i < 237 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 119 ≤ n → n ≤ 355 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 119), ?_⟩
  have h := M_ok (n - 119) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 119 ≤ n → n + 119 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 119 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 119 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (119 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36111224
