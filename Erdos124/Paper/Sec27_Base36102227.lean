import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 22, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 22, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `424` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·57 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36102227

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 22, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 57

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (22, 1),
   (3, 3), (27, 1), (6, 2), (3, 4), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (22, 1),
   (3, 3), (27, 1), (6, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (22, 2), (3, 6), (27, 2),
   (10, 3), (6, 4), (3, 7), (3, 8), (6, 5),
   (10, 4), (22, 3), (3, 9), (27, 3), (6, 6),
   (3, 10), (10, 5), (3, 11), (22, 4), (6, 7),
   (3, 12), (27, 4), (10, 6), (3, 13), (6, 8),
   (3, 14), (22, 5), (10, 7), (6, 9), (3, 15),
   (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 480 + 57 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     97, 51, 56, 98, 53, 57, 99, 54, 58, 101, 55, 59,
     102, 106, 61, 103, 107, 62, 165, 109, 63, 166, 110, 157,
     167, 111, 158, 257, 115, 120, 258, 117, 121, 224, 118, 122,
     225, 119, 123, 226, 181, 125, 227, 182, 126, 229, 183, 127,
     230, 234, 189, 231, 235, 190, 289, 237, 191, 290, 238, 281,
     291, 239, 282, 293]
  , [     243, 248, 294, 245, 249, 295, 246, 250, 389, 247, 251, 390,
     302, 253, 352, 303, 254, 353, 307, 255, 354, 309, 313, 355,
     310, 314, 357, 311, 315, 358, 362, 317, 359, 363, 318, 421,
     365, 319, 422, 366, 413, 423, 367, 414, 570, 371, 376, 571,
     373, 377, 480, 374, 378, 481, 375, 379, 482, 437, 381, 483,
     438, 382, 485, 439]
  , [     383, 486, 490, 445, 487, 491, 446, 634, 493, 447, 635, 494,
     693, 637, 495, 694, 638, 499, 504, 639, 501, 505, 701, 502,
     506, 702, 503, 507, 703, 802, 509, 793, 803, 510, 794, 805,
     511, 760, 806, 757, 761, 807, 758, 762, 901, 759, 763, 902,
     814, 765, 864, 815, 766, 865, 819, 767, 866, 821, 825, 867,
     822, 826, 869, 823]
  , [     827, 870, 874, 829, 871, 875, 830, 933, 877, 831, 934, 878,
     925, 935, 879, 926, 1069, 883, 888, 1070, 885, 889, 992, 886,
     890, 993, 887, 891, 994, 949, 893, 995, 950, 894, 997, 951,
     895, 998, 1002, 957, 999, 1003, 958, 1133, 1005, 959, 1134, 1006,
     1191, 1135, 1007, 1281, 1139, 1011, 1016, 1141, 1013, 1017, 1142, 1014,
     1018, 1143, 1015, 1019]
  , [     1205, 1149, 1021, 1206, 1150, 1022, 1207, 1151, 1023, 1258, 1213, 1255,
     1259, 1214, 1313, 1261, 1215, 1314, 1262, 1305, 1315, 1263, 1306, 1317,
     1267, 1272, 1318, 1269, 1273, 1319, 1270, 1274, 1413, 1271, 1275, 1414,
     1326, 1277, 1376, 1327, 1278, 1377, 1331, 1279, 1378, 1333, 1337, 1379,
     1334, 1338, 1381, 1335, 1339, 1382, 1386, 1341, 1383, 1387, 1342, 1445,
     1389, 1343, 1446, 1390]
  , [     1437, 1447, 1391, 1438, 1594, 1395, 1400, 1595, 1397, 1401, 1504, 1398,
     1402, 1505, 1399, 1403, 1506, 1461, 1405, 1507, 1462, 1406, 1509, 1463,
     1407, 1510, 1514, 1469, 1511, 1515, 1470, 1658, 1517, 1471, 1659, 1518,
     1717, 1661, 1519, 1718, 1662, 1523, 1528, 1663, 1525, 1529, 1725, 1526,
     1530, 1726, 1527, 1531, 1727, 1826, 1533, 1817, 1827, 1534, 1818, 1829,
     1535, 1784, 1830, 1781]
  , [     1785, 1831, 1782, 1786, 1925, 1783, 1787, 1926, 1838, 1789, 1888, 1839,
     1790, 1889, 1843, 1791, 1890, 1845, 1849, 1891, 1846, 1850, 1893, 1847,
     1851, 1894, 1898, 1853, 1895, 1899, 1854, 1957, 1901, 1855, 1958, 1902,
     1949, 1959, 1903, 1950]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 424,
    maskSum lsU (getMask i) = i + 57 := by decide

theorem M_ok : ∀ i ∈ Finset.range 424,
    maskSum lsU (getMask i) = i + 57 := by
  intro i hi
  have hi' : i < 424 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 57 ≤ n → n ≤ 480 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 57), ?_⟩
  have h := M_ok (n - 57) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 57 ≤ n → n + 57 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 57 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 57 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (57 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36102227
