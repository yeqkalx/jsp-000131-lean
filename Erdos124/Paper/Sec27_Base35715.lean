import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `396` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·88 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35715

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 88

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (15, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (15, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (15, 2), (3, 5), (7, 3), (5, 4), (3, 6),
   (3, 7), (7, 4), (5, 5), (15, 3), (3, 8),
   (5, 6), (7, 5), (3, 9), (15, 4), (3, 10),
   (5, 7), (7, 6), (3, 11), (5, 8), (3, 12),
   (15, 5), (7, 7), (3, 13), (5, 9), (3, 14),
   (7, 8), (5, 10), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 483 + 88 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     126, 167, 172, 127, 177, 173, 178, 174, 180, 179, 175, 181,
     207, 182, 270, 186, 183, 188, 187, 220, 189, 227, 190, 229,
     222, 191, 291, 223, 231, 236, 235, 241, 237, 242, 238, 244,
     243, 239, 245, 302, 246, 307, 250, 247, 252, 251, 520, 253,
     311, 254, 315, 348, 255, 355, 318, 357, 350, 319, 396, 351,
     359, 364, 363, 369]
  , [     365, 370, 366, 372, 371, 367, 373, 410, 374, 412, 378, 375,
     380, 379, 414, 381, 561, 382, 423, 428, 383, 433, 429, 434,
     430, 436, 435, 431, 437, 463, 438, 604, 442, 439, 444, 443,
     476, 445, 483, 446, 485, 478, 447, 625, 479, 487, 492, 491,
     497, 493, 498, 494, 500, 499, 495, 501, 636, 502, 670, 506,
     503, 508, 507, 684]
  , [     509, 689, 510, 690, 686, 511, 691, 687, 693, 719, 694, 782,
     698, 695, 700, 699, 732, 701, 739, 702, 741, 734, 703, 803,
     735, 743, 748, 747, 753, 749, 754, 750, 756, 755, 751, 757,
     814, 758, 819, 762, 759, 764, 763, 1053, 765, 823, 766, 827,
     860, 767, 867, 830, 869, 862, 831, 908, 863, 871, 876, 875,
     881, 877, 882, 878]
  , [     884, 883, 879, 885, 922, 886, 924, 890, 887, 892, 891, 926,
     893, 1132, 894, 935, 940, 895, 945, 941, 946, 942, 948, 947,
     943, 949, 975, 950, 1148, 954, 951, 956, 955, 988, 957, 995,
     958, 997, 990, 959, 1198, 991, 999, 1004, 1003, 1009, 1005, 1010,
     1006, 1012, 1011, 1007, 1013, 1213, 1014, 1214, 1018, 1015, 1020, 1019,
     1247, 1021, 1260, 1022]
  , [     1265, 1261, 1023, 1262, 1268, 1267, 1263, 1269, 1326, 1270, 1331, 1274,
     1271, 1276, 1275, 1544, 1277, 1335, 1278, 1339, 1372, 1279, 1379, 1342,
     1381, 1374, 1343, 1420, 1375, 1383, 1388, 1387, 1393, 1389, 1394, 1390,
     1396, 1395, 1391, 1397, 1434, 1398, 1436, 1402, 1399, 1404, 1403, 1438,
     1405, 1585, 1406, 1447, 1452, 1407, 1457, 1453, 1458, 1454, 1460, 1459,
     1455, 1461, 1487, 1462]
  , [     1628, 1466, 1463, 1468, 1467, 1500, 1469, 1507, 1470, 1509, 1502, 1471,
     1649, 1503, 1511, 1516, 1515, 1521, 1517, 1522, 1518, 1524, 1523, 1519,
     1525, 1660, 1526, 1694, 1530, 1527, 1532, 1531, 1708, 1533, 1713, 1534,
     1714, 1710, 1535, 1715, 1711, 1717, 1743, 1718, 1806, 1722, 1719, 1724,
     1723, 1756, 1725, 1763, 1726, 1765, 1758, 1727, 1827, 1759, 1767, 1772,
     1771, 1777, 1773, 1778]
  , [     1774, 1780, 1779, 1775, 1781, 1838, 1782, 1843, 1786, 1783, 1788, 1787]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 396,
    maskSum lsU (getMask i) = i + 88 := by decide

theorem M_ok : ∀ i ∈ Finset.range 396,
    maskSum lsU (getMask i) = i + 88 := by
  intro i hi
  have hi' : i < 396 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 88 ≤ n → n ≤ 483 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 88), ?_⟩
  have h := M_ok (n - 88) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 88 ≤ n → n + 88 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 88 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 88 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (88 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35715
