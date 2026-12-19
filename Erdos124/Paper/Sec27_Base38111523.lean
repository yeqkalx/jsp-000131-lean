import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 15, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 15, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `392` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·98 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111523

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 15, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 98

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2), (3, 5), (8, 3), (23, 2), (3, 6),
   (11, 3), (3, 7), (15, 3), (8, 4), (3, 8),
   (23, 3), (11, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (11, 5), (3, 11), (8, 6), (23, 4),
   (3, 12), (15, 5), (3, 13), (11, 6), (8, 7),
   (3, 14), (23, 5), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 489 + 98 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     154, 151, 196, 155, 157, 197, 166, 177, 170, 158, 198, 171,
     159, 180, 271, 179, 181, 174, 185, 211, 175, 182, 217, 186,
     183, 214, 187, 189, 215, 287, 219, 221, 190, 230, 241, 191,
     222, 303, 235, 223, 244, 311, 243, 245, 238, 249, 525, 239,
     246, 318, 250, 247, 319, 251, 253, 363, 351, 372, 387, 254,
     373, 366, 255, 550]
  , [     367, 374, 394, 378, 375, 395, 379, 381, 563, 403, 405, 398,
     382, 449, 399, 383, 570, 410, 407, 452, 411, 413, 453, 422,
     433, 426, 414, 454, 427, 415, 436, 619, 435, 437, 430, 441,
     467, 431, 438, 473, 442, 439, 470, 443, 445, 471, 635, 475,
     477, 446, 486, 497, 447, 478, 655, 491, 479, 500, 663, 499,
     501, 494, 505, 678]
  , [     495, 502, 670, 506, 503, 671, 507, 509, 691, 693, 686, 697,
     510, 687, 694, 511, 698, 695, 726, 699, 701, 727, 799, 731,
     733, 702, 742, 753, 703, 734, 815, 747, 735, 756, 823, 755,
     757, 750, 761, 1062, 751, 758, 830, 762, 759, 831, 763, 765,
     875, 863, 884, 899, 766, 885, 878, 767, 1082, 879, 886, 906,
     890, 887, 907, 891]
  , [     893, 1086, 915, 917, 910, 894, 961, 911, 895, 1140, 922, 919,
     964, 923, 925, 965, 934, 945, 938, 926, 966, 939, 927, 948,
     1282, 947, 949, 942, 953, 979, 943, 950, 985, 954, 951, 982,
     955, 957, 983, 1190, 987, 989, 958, 998, 1009, 959, 990, 1295,
     1003, 991, 1012, 1209, 1011, 1013, 1006, 1017, 1210, 1007, 1014, 1211,
     1018, 1015, 1311, 1019]
  , [     1021, 1214, 1254, 1265, 1215, 1022, 1327, 1259, 1023, 1268, 1335, 1267,
     1269, 1262, 1273, 1549, 1263, 1270, 1342, 1274, 1271, 1343, 1275, 1277,
     1387, 1375, 1396, 1411, 1278, 1397, 1390, 1279, 1574, 1391, 1398, 1418,
     1402, 1399, 1419, 1403, 1405, 1587, 1427, 1429, 1422, 1406, 1473, 1423,
     1407, 1594, 1434, 1431, 1476, 1435, 1437, 1477, 1446, 1457, 1450, 1438,
     1478, 1451, 1439, 1460]
  , [     1643, 1459, 1461, 1454, 1465, 1491, 1455, 1462, 1497, 1466, 1463, 1494,
     1467, 1469, 1495, 1659, 1499, 1501, 1470, 1510, 1521, 1471, 1502, 1679,
     1515, 1503, 1524, 1687, 1523, 1525, 1518, 1529, 1702, 1519, 1526, 1694,
     1530, 1527, 1695, 1531, 1533, 1715, 1717, 1710, 1721, 1534, 1711, 1718,
     1535, 1722, 1719, 1750, 1723, 1725, 1751, 1823, 1755, 1757, 1726, 1766,
     1777, 1727, 1758, 1839]
  , [     1771, 1759, 1780, 1847, 1779, 1781, 1774, 1785]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 392,
    maskSum lsU (getMask i) = i + 98 := by decide

theorem M_ok : ∀ i ∈ Finset.range 392,
    maskSum lsU (getMask i) = i + 98 := by
  intro i hi
  have hi' : i < 392 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 98 ≤ n → n ≤ 489 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 98), ?_⟩
  have h := M_ok (n - 98) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 98 ≤ n → n + 98 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 98 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 98 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (98 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111523
