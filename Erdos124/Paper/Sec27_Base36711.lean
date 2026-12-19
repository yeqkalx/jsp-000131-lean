import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `333` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·117 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36711

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 117

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (11, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (11, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (11, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (7, 3), (3, 6), (6, 4),
   (11, 3), (3, 7), (7, 4), (3, 8), (6, 5),
   (11, 4), (7, 5), (3, 9), (6, 6), (3, 10),
   (7, 6), (11, 5), (3, 11), (6, 7), (3, 12),
   (7, 7), (3, 13), (6, 8), (11, 6), (3, 14),
   (7, 8), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 449 + 117 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     287, 222, 228, 297, 223, 229, 240, 233, 230, 241, 234, 231,
     242, 235, 237, 243, 245, 238, 249, 246, 239, 250, 247, 345,
     251, 253, 346, 319, 254, 347, 349, 255, 397, 350, 356, 398,
     351, 357, 368, 361, 358, 369, 362, 359, 370, 363, 365, 371,
     373, 366, 377, 374, 367, 378, 375, 426, 379, 381, 427, 429,
     382, 437, 430, 383]
  , [     438, 431, 442, 439, 461, 443, 445, 462, 473, 446, 463, 474,
     447, 613, 475, 477, 614, 625, 478, 484, 626, 479, 485, 496,
     489, 486, 497, 490, 487, 498, 491, 493, 499, 501, 494, 505,
     502, 495, 506, 503, 694, 507, 509, 695, 717, 510, 701, 718,
     511, 702, 719, 730, 703, 1035, 731, 733, 1045, 799, 734, 740,
     809, 735, 741, 752]
  , [     745, 742, 753, 746, 743, 754, 747, 749, 755, 757, 750, 761,
     758, 751, 762, 759, 857, 763, 765, 858, 831, 766, 859, 861,
     767, 909, 862, 868, 910, 863, 869, 880, 873, 870, 881, 874,
     871, 882, 875, 877, 883, 885, 878, 889, 886, 879, 890, 887,
     938, 891, 893, 939, 941, 894, 949, 942, 895, 950, 943, 954,
     951, 973, 955, 957]
  , [     974, 985, 958, 975, 986, 959, 1151, 987, 989, 1210, 1207, 990,
     996, 1213, 991, 997, 1008, 1001, 998, 1009, 1002, 999, 1010, 1003,
     1005, 1011, 1013, 1006, 1017, 1014, 1007, 1018, 1015, 1265, 1019, 1021,
     1266, 1259, 1022, 1267, 1269, 1023, 1273, 1270, 1263, 1274, 1271, 1369,
     1275, 1277, 1370, 1343, 1278, 1371, 1373, 1279, 1421, 1374, 1380, 1422,
     1375, 1381, 1392, 1385]
  , [     1382, 1393, 1386, 1383, 1394, 1387, 1389, 1395, 1397, 1390, 1401, 1398,
     1391, 1402, 1399, 1450, 1403, 1405, 1451, 1453, 1406, 1461, 1454, 1407,
     1462, 1455, 1466, 1463, 1485, 1467, 1469, 1486, 1497, 1470, 1487, 1498,
     1471, 1637, 1499, 1501, 1638, 1649, 1502, 1508, 1650, 1503, 1509, 1520,
     1513, 1510, 1521, 1514, 1511, 1522, 1515, 1517, 1523, 1525, 1518, 1529,
     1526, 1519, 1530, 1527]
  , [     1718, 1531, 1533, 1719, 1741, 1534, 1725, 1742, 1535, 1726, 1743, 1754,
     1727]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 333,
    maskSum lsU (getMask i) = i + 117 := by decide

theorem M_ok : ∀ i ∈ Finset.range 333,
    maskSum lsU (getMask i) = i + 117 := by
  intro i hi
  have hi' : i < 333 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 117 ≤ n → n ≤ 449 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 117), ?_⟩
  have h := M_ok (n - 117) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 117 ≤ n → n + 117 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 117 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 117 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (117 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36711
