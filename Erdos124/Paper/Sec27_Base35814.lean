import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `386` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·86 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35814

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 86

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (14, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (14, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (14, 2), (3, 5), (8, 3), (5, 4), (3, 6),
   (3, 7), (14, 3), (5, 5), (8, 4), (3, 8),
   (5, 6), (3, 9), (8, 5), (14, 4), (3, 10),
   (5, 7), (3, 11), (8, 6), (5, 8), (3, 12),
   (14, 5), (3, 13), (5, 9), (8, 7), (3, 14),
   (14, 6), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 471 + 86 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     125, 152, 126, 143, 153, 127, 154, 265, 151, 155, 194, 163,
     157, 195, 158, 169, 166, 159, 198, 167, 171, 199, 178, 173,
     210, 174, 184, 206, 175, 185, 182, 186, 214, 183, 187, 215,
     219, 189, 227, 190, 301, 222, 191, 230, 223, 303, 231, 235,
     314, 242, 237, 315, 238, 248, 317, 239, 249, 246, 250, 319,
     247, 251, 385, 359]
  , [     253, 537, 254, 365, 392, 255, 376, 393, 367, 377, 374, 378,
     395, 375, 379, 397, 551, 381, 408, 382, 399, 409, 383, 410,
     590, 407, 411, 450, 419, 413, 451, 414, 425, 422, 415, 454,
     423, 427, 455, 434, 429, 466, 430, 440, 462, 431, 441, 438,
     442, 470, 439, 443, 471, 475, 445, 483, 446, 631, 478, 447,
     486, 479, 664, 487]
  , [     491, 665, 498, 493, 777, 494, 504, 706, 495, 505, 502, 506,
     681, 503, 507, 710, 679, 509, 711, 510, 685, 722, 511, 696,
     718, 687, 697, 694, 698, 726, 695, 699, 727, 731, 701, 739,
     702, 813, 734, 703, 742, 735, 815, 743, 747, 826, 754, 749,
     827, 750, 760, 829, 751, 761, 758, 762, 831, 759, 763, 897,
     871, 765, 1146, 766]
  , [     877, 904, 767, 888, 905, 879, 889, 886, 890, 907, 887, 891,
     909, 1179, 893, 920, 894, 911, 921, 895, 922, 1183, 919, 923,
     962, 931, 925, 963, 926, 937, 934, 927, 966, 935, 939, 967,
     946, 941, 978, 942, 952, 974, 943, 953, 950, 954, 982, 951,
     955, 983, 987, 957, 995, 958, 1261, 990, 959, 998, 991, 1263,
     999, 1003, 1274, 1010]
  , [     1005, 1275, 1006, 1016, 1277, 1007, 1017, 1014, 1018, 1279, 1015, 1019,
     1391, 1401, 1021, 1402, 1022, 1399, 1403, 1023, 1575, 1405, 1432, 1406,
     1423, 1433, 1407, 1434, 1614, 1431, 1435, 1474, 1443, 1437, 1475, 1438,
     1449, 1446, 1439, 1478, 1447, 1451, 1479, 1458, 1453, 1490, 1454, 1464,
     1486, 1455, 1465, 1462, 1466, 1494, 1463, 1467, 1495, 1499, 1469, 1507,
     1470, 1655, 1502, 1471]
  , [     1510, 1503, 1688, 1511, 1515, 1689, 1522, 1517, 1801, 1518, 1528, 1730,
     1519, 1529, 1526, 1530, 1705, 1527, 1531, 1734, 1703, 1533, 1735, 1534,
     1709, 1746, 1535, 1720, 1742, 1711, 1721, 1718, 1722, 1750, 1719, 1723,
     1751, 1755, 1725, 1763, 1726, 1837, 1758, 1727, 1766, 1759, 1839, 1767,
     1771, 1850, 1778, 1773, 1851, 1774, 1784, 1853, 1775, 1785, 1782, 1786,
     1855, 1783, 1787, 1921]
  , [     1895, 1789]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 386,
    maskSum lsU (getMask i) = i + 86 := by decide

theorem M_ok : ∀ i ∈ Finset.range 386,
    maskSum lsU (getMask i) = i + 86 := by
  intro i hi
  have hi' : i < 386 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 86 ≤ n → n ≤ 471 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 86), ?_⟩
  have h := M_ok (n - 86) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 86 ≤ n → n + 86 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 86 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 86 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (86 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35814
