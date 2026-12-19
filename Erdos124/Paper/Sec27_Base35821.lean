import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `444` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·84 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35821

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 84

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (21, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (21, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5), (21, 2), (8, 3), (5, 4), (3, 6),
   (3, 7), (5, 5), (8, 4), (3, 8), (21, 3),
   (5, 6), (3, 9), (8, 5), (3, 10), (5, 7),
   (3, 11), (21, 4), (8, 6), (5, 8), (3, 12),
   (3, 13), (5, 9), (8, 7), (21, 5), (3, 14),
   (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 527 + 84 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     117, 121, 118, 122, 145, 119, 123, 192, 161, 125, 152, 126,
     149, 153, 127, 154, 165, 151, 155, 170, 198, 157, 171, 158,
     203, 173, 159, 174, 208, 177, 175, 178, 207, 210, 179, 184,
     211, 181, 185, 182, 186, 214, 183, 187, 215, 219, 189, 303,
     190, 235, 222, 191, 237, 223, 238, 313, 241, 239, 242, 311,
     315, 243, 248, 317]
  , [     245, 249, 246, 250, 319, 247, 251, 366, 389, 253, 367, 254,
     538, 391, 255, 376, 554, 373, 377, 374, 378, 401, 375, 379,
     448, 417, 381, 408, 382, 405, 409, 383, 410, 421, 407, 411,
     426, 454, 413, 427, 414, 459, 429, 415, 430, 464, 433, 431,
     434, 463, 466, 435, 440, 467, 437, 441, 438, 442, 470, 439,
     443, 471, 475, 445]
  , [     634, 446, 491, 478, 447, 493, 479, 494, 638, 497, 495, 498,
     666, 677, 499, 504, 682, 501, 505, 502, 506, 715, 503, 507,
     686, 720, 509, 687, 510, 719, 722, 511, 696, 723, 693, 697,
     694, 698, 726, 695, 699, 727, 731, 701, 815, 702, 747, 734,
     703, 749, 735, 750, 825, 753, 751, 754, 823, 827, 755, 760,
     829, 757, 761, 758]
  , [     762, 831, 759, 763, 878, 901, 765, 879, 766, 1067, 903, 767,
     888, 1055, 885, 889, 886, 890, 913, 887, 891, 960, 929, 893,
     920, 894, 917, 921, 895, 922, 933, 919, 923, 938, 966, 925,
     939, 926, 971, 941, 927, 942, 976, 945, 943, 946, 975, 978,
     947, 952, 979, 949, 953, 950, 954, 982, 951, 955, 983, 987,
     957, 1176, 958, 1003]
  , [     990, 959, 1005, 991, 1006, 1179, 1009, 1007, 1010, 1195, 1182, 1011,
     1016, 1183, 1013, 1017, 1014, 1018, 1202, 1015, 1019, 1203, 1208, 1021,
     1205, 1022, 1206, 1210, 1023, 1207, 1211, 1239, 1243, 1213, 1327, 1214,
     1259, 1246, 1215, 1261, 1247, 1262, 1337, 1265, 1263, 1266, 1335, 1339,
     1267, 1272, 1341, 1269, 1273, 1270, 1274, 1343, 1271, 1275, 1390, 1413,
     1277, 1391, 1278, 1562]
  , [     1415, 1279, 1400, 1578, 1397, 1401, 1398, 1402, 1425, 1399, 1403, 1472,
     1441, 1405, 1432, 1406, 1429, 1433, 1407, 1434, 1445, 1431, 1435, 1450,
     1478, 1437, 1451, 1438, 1483, 1453, 1439, 1454, 1488, 1457, 1455, 1458,
     1487, 1490, 1459, 1464, 1491, 1461, 1465, 1462, 1466, 1494, 1463, 1467,
     1495, 1499, 1469, 1658, 1470, 1515, 1502, 1471, 1517, 1503, 1518, 1662,
     1521, 1519, 1522, 1690]
  , [     1701, 1523, 1528, 1706, 1525, 1529, 1526, 1530, 1739, 1527, 1531, 1710,
     1744, 1533, 1711, 1534, 1743, 1746, 1535, 1720, 1747, 1717, 1721, 1718,
     1722, 1750, 1719, 1723, 1751, 1755, 1725, 1839, 1726, 1771, 1758, 1727,
     1773, 1759, 1774, 1849, 1777, 1775, 1778, 1847, 1851, 1779, 1784, 1853,
     1781, 1785, 1782, 1786, 1855, 1783, 1787, 1902, 1925, 1789, 1903, 1790]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 444,
    maskSum lsU (getMask i) = i + 84 := by decide

theorem M_ok : ∀ i ∈ Finset.range 444,
    maskSum lsU (getMask i) = i + 84 := by
  intro i hi
  have hi' : i < 444 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 84 ≤ n → n ≤ 527 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 84), ?_⟩
  have h := M_ok (n - 84) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 84 ≤ n → n + 84 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 84 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 84 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (84 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35821
