import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 15, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 15, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `412` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·86 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111519

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 15, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 86

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2), (3, 5), (19, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (15, 3), (8, 4), (3, 8),
   (19, 3), (11, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (19, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (15, 5), (3, 13), (11, 6), (8, 7),
   (19, 5), (3, 14), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 497 + 86 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 141, 148, 126, 147, 149, 127, 153, 163, 143, 150, 169,
     154, 151, 166, 155, 157, 167, 269, 171, 173, 158, 198, 179,
     159, 174, 185, 203, 175, 182, 279, 186, 183, 206, 187, 189,
     207, 214, 233, 218, 190, 230, 219, 191, 231, 303, 235, 237,
     222, 311, 243, 223, 238, 249, 342, 239, 246, 318, 250, 247,
     319, 251, 253, 363]
  , [     365, 350, 527, 254, 351, 366, 255, 389, 367, 374, 400, 378,
     375, 401, 379, 381, 563, 395, 397, 404, 382, 403, 405, 383,
     409, 419, 399, 406, 425, 410, 407, 422, 411, 413, 423, 603,
     427, 429, 414, 454, 435, 415, 430, 441, 459, 431, 438, 645,
     442, 439, 462, 443, 445, 463, 470, 489, 474, 446, 486, 475,
     447, 487, 661, 491]
  , [     493, 478, 655, 499, 479, 494, 505, 678, 495, 502, 679, 506,
     503, 685, 507, 509, 691, 671, 686, 697, 510, 687, 694, 511,
     698, 695, 718, 699, 701, 719, 726, 745, 730, 702, 742, 731,
     703, 743, 815, 747, 749, 734, 823, 755, 735, 750, 761, 854,
     751, 758, 830, 762, 759, 831, 763, 765, 875, 877, 862, 1081,
     766, 863, 878, 767]
  , [     901, 879, 886, 912, 890, 887, 913, 891, 893, 1086, 907, 909,
     916, 894, 915, 917, 895, 921, 931, 911, 918, 937, 922, 919,
     934, 923, 925, 935, 1143, 939, 941, 926, 966, 947, 927, 942,
     953, 971, 943, 950, 1177, 954, 951, 974, 955, 957, 975, 982,
     1001, 986, 958, 998, 987, 959, 999, 1222, 1003, 1005, 990, 1209,
     1011, 991, 1006, 1017]
  , [     1210, 1007, 1014, 1211, 1018, 1015, 1238, 1019, 1021, 1214, 1254, 1243,
     1215, 1022, 1327, 1259, 1023, 1246, 1335, 1267, 1247, 1262, 1273, 1366,
     1263, 1270, 1342, 1274, 1271, 1343, 1275, 1277, 1387, 1389, 1374, 1551,
     1278, 1375, 1390, 1279, 1413, 1391, 1398, 1424, 1402, 1399, 1425, 1403,
     1405, 1587, 1419, 1421, 1428, 1406, 1427, 1429, 1407, 1433, 1443, 1423,
     1430, 1449, 1434, 1431]
  , [     1446, 1435, 1437, 1447, 1627, 1451, 1453, 1438, 1478, 1459, 1439, 1454,
     1465, 1483, 1455, 1462, 1669, 1466, 1463, 1486, 1467, 1469, 1487, 1494,
     1513, 1498, 1470, 1510, 1499, 1471, 1511, 1685, 1515, 1517, 1502, 1679,
     1523, 1503, 1518, 1529, 1702, 1519, 1526, 1703, 1530, 1527, 1709, 1531,
     1533, 1715, 1695, 1710, 1721, 1534, 1711, 1718, 1535, 1722, 1719, 1742,
     1723, 1725, 1743, 1750]
  , [     1769, 1754, 1726, 1766, 1755, 1727, 1767, 1839, 1771, 1773, 1758, 1847,
     1779, 1759, 1774, 1785, 1878, 1775, 1782, 1854, 1786, 1783, 1855, 1787,
     1789, 1899, 1901, 1886]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 412,
    maskSum lsU (getMask i) = i + 86 := by decide

theorem M_ok : ∀ i ∈ Finset.range 412,
    maskSum lsU (getMask i) = i + 86 := by
  intro i hi
  have hi' : i < 412 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 86 ≤ n → n ≤ 497 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base38111519
