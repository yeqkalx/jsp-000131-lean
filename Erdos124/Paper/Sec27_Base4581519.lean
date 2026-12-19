import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 15, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 15, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `389` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·91 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581519

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 15, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 91

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (15, 2), (4, 4), (19, 2), (8, 3), (5, 4),
   (4, 5), (5, 5), (15, 3), (4, 6), (8, 4),
   (19, 3), (5, 6), (4, 7), (8, 5), (15, 4),
   (4, 8), (5, 7), (19, 4), (4, 9), (8, 6),
   (5, 8), (15, 5), (4, 10), (5, 9), (8, 7),
   (19, 5), (4, 11), (5, 10), (15, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 479 + 91 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     141, 127, 150, 194, 152, 143, 151, 168, 153, 154, 197, 169,
     156, 155, 208, 172, 157, 158, 202, 173, 174, 159, 203, 184,
     175, 183, 206, 185, 186, 216, 207, 188, 187, 217, 218, 189,
     190, 220, 219, 514, 191, 221, 222, 515, 237, 238, 223, 518,
     248, 239, 247, 519, 249, 250, 391, 530, 252, 251, 402, 531,
     253, 254, 403, 534]
  , [     397, 255, 406, 450, 408, 399, 407, 424, 409, 410, 453, 425,
     412, 411, 464, 428, 413, 414, 458, 429, 430, 415, 459, 440,
     431, 439, 462, 441, 442, 472, 463, 444, 443, 473, 474, 445,
     446, 476, 475, 606, 447, 477, 478, 607, 493, 494, 479, 631,
     504, 495, 503, 647, 505, 506, 635, 658, 508, 507, 638, 659,
     509, 510, 639, 662]
  , [     706, 511, 655, 663, 680, 665, 666, 709, 681, 668, 667, 720,
     684, 669, 670, 714, 685, 686, 671, 715, 696, 687, 695, 718,
     697, 698, 728, 719, 700, 699, 729, 730, 701, 702, 732, 731,
     1090, 703, 733, 734, 1064, 749, 750, 735, 1065, 760, 751, 759,
     1068, 761, 762, 903, 1069, 764, 763, 914, 1080, 765, 766, 915,
     1081, 909, 767, 918]
  , [     962, 920, 911, 919, 936, 921, 922, 965, 937, 924, 923, 976,
     940, 925, 926, 970, 941, 942, 927, 971, 952, 943, 951, 974,
     953, 954, 984, 975, 956, 955, 985, 986, 957, 958, 988, 987,
     1218, 959, 989, 990, 1192, 1005, 1006, 991, 1193, 1016, 1007, 1015,
     1196, 1017, 1018, 1226, 1197, 1020, 1019, 1227, 1208, 1021, 1022, 1230,
     1209, 1210, 1023, 1231]
  , [     1212, 1211, 1241, 1242, 1213, 1214, 1244, 1243, 1538, 1215, 1245, 1246,
     1539, 1261, 1262, 1247, 1542, 1272, 1263, 1271, 1543, 1273, 1274, 1415,
     1554, 1276, 1275, 1426, 1555, 1277, 1278, 1427, 1558, 1421, 1279, 1430,
     1474, 1432, 1423, 1431, 1448, 1433, 1434, 1477, 1449, 1436, 1435, 1488,
     1452, 1437, 1438, 1482, 1453, 1454, 1439, 1483, 1464, 1455, 1463, 1486,
     1465, 1466, 1496, 1487]
  , [     1468, 1467, 1497, 1498, 1469, 1470, 1500, 1499, 1630, 1471, 1501, 1502,
     1631, 1517, 1518, 1503, 1655, 1528, 1519, 1527, 1671, 1529, 1530, 1659,
     1682, 1532, 1531, 1662, 1683, 1533, 1534, 1663, 1686, 1730, 1535, 1679,
     1687, 1704, 1689, 1690, 1733, 1705, 1692, 1691, 1744, 1708, 1693, 1694,
     1738, 1709, 1710, 1695, 1739, 1720, 1711, 1719, 1742, 1721, 1722, 1752,
     1743, 1724, 1723, 1753]
  , [     1754, 1725, 1726, 1756, 1755]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 389,
    maskSum lsU (getMask i) = i + 91 := by decide

theorem M_ok : ∀ i ∈ Finset.range 389,
    maskSum lsU (getMask i) = i + 91 := by
  intro i hi
  have hi' : i < 389 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 91 ≤ n → n ≤ 479 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 91), ?_⟩
  have h := M_ok (n - 91) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 91 ≤ n → n + 91 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 91 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 91 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (91 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581519
