import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 24, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 24, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `421` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·60 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36102428

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 24, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 60

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (24, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (24, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (24, 2), (3, 6), (28, 2),
   (10, 3), (6, 4), (3, 7), (3, 8), (6, 5),
   (10, 4), (24, 3), (3, 9), (28, 3), (6, 6),
   (3, 10), (10, 5), (3, 11), (6, 7), (24, 4),
   (3, 12), (28, 4), (10, 6), (3, 13), (6, 8),
   (3, 14), (24, 5), (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 480 + 60 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     51, 56, 88, 53, 57, 89, 54, 58, 90, 55, 59, 91,
     149, 61, 93, 150, 62, 94, 151, 63, 95, 167, 113, 111,
     257, 114, 205, 176, 115, 120, 177, 117, 121, 178, 118, 122,
     179, 119, 123, 181, 185, 125, 182, 186, 126, 183, 187, 127,
     273, 189, 221, 274, 190, 222, 275, 191, 223, 277, 241, 239,
     278, 242, 329, 279]
  , [     243, 248, 295, 245, 249, 389, 246, 250, 304, 247, 251, 305,
     303, 253, 306, 338, 254, 307, 312, 255, 309, 313, 345, 310,
     314, 346, 311, 315, 347, 405, 317, 349, 406, 318, 350, 407,
     319, 351, 423, 369, 367, 601, 370, 461, 432, 371, 376, 433,
     373, 377, 434, 374, 378, 435, 375, 379, 437, 441, 381, 438,
     442, 382, 439, 443]
  , [     383, 632, 445, 477, 633, 446, 478, 634, 447, 479, 635, 497,
     495, 637, 498, 698, 638, 499, 504, 639, 501, 505, 733, 502,
     506, 734, 503, 507, 735, 789, 509, 751, 790, 510, 841, 791,
     511, 760, 807, 757, 761, 901, 758, 762, 816, 759, 763, 817,
     815, 765, 818, 850, 766, 819, 824, 767, 821, 825, 857, 822,
     826, 858, 823, 827]
  , [     859, 917, 829, 861, 918, 830, 862, 919, 831, 863, 935, 881,
     879, 1054, 882, 973, 944, 883, 888, 945, 885, 889, 946, 886,
     890, 947, 887, 891, 949, 953, 893, 950, 954, 894, 951, 955,
     895, 1085, 957, 989, 1086, 958, 990, 1087, 959, 991, 1137, 1009,
     1007, 1138, 1010, 1200, 1139, 1011, 1016, 1141, 1013, 1017, 1142, 1014,
     1018, 1143, 1015, 1019]
  , [     1209, 1149, 1021, 1210, 1150, 1022, 1211, 1151, 1023, 1213, 1245, 1298,
     1214, 1246, 1299, 1215, 1247, 1301, 1265, 1263, 1302, 1266, 1353, 1303,
     1267, 1272, 1319, 1269, 1273, 1413, 1270, 1274, 1328, 1271, 1275, 1329,
     1327, 1277, 1330, 1362, 1278, 1331, 1336, 1279, 1333, 1337, 1369, 1334,
     1338, 1370, 1335, 1339, 1371, 1429, 1341, 1373, 1430, 1342, 1374, 1431,
     1343, 1375, 1447, 1393]
  , [     1391, 1625, 1394, 1485, 1456, 1395, 1400, 1457, 1397, 1401, 1458, 1398,
     1402, 1459, 1399, 1403, 1461, 1465, 1405, 1462, 1466, 1406, 1463, 1467,
     1407, 1656, 1469, 1501, 1657, 1470, 1502, 1658, 1471, 1503, 1659, 1521,
     1519, 1661, 1522, 1722, 1662, 1523, 1528, 1663, 1525, 1529, 1757, 1526,
     1530, 1758, 1527, 1531, 1759, 1813, 1533, 1775, 1814, 1534, 1865, 1815,
     1535, 1784, 1831, 1781]
  , [     1785, 1925, 1782, 1786, 1840, 1783, 1787, 1841, 1839, 1789, 1842, 1874,
     1790, 1843, 1848, 1791, 1845, 1849, 1881, 1846, 1850, 1882, 1847, 1851,
     1883, 1941, 1853, 1885, 1942, 1854, 1886, 1943, 1855, 1887, 1959, 1905,
     1903]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 421,
    maskSum lsU (getMask i) = i + 60 := by decide

theorem M_ok : ∀ i ∈ Finset.range 421,
    maskSum lsU (getMask i) = i + 60 := by
  intro i hi
  have hi' : i < 421 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 60 ≤ n → n ≤ 480 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 60), ?_⟩
  have h := M_ok (n - 60) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 60 ≤ n → n + 60 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 60 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 60 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (60 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36102428
