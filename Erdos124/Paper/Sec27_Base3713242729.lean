import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 13, 24, 27, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 13, 24, 27, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `327` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·56 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3713242729

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 13, 24, 27, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 56

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (24, 1),
   (3, 3), (27, 1), (29, 1), (7, 2), (3, 4),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (24, 1),
   (3, 3), (27, 1), (29, 1), (7, 2), (3, 4),
   (13, 2), (3, 5), (7, 3), (24, 2), (3, 6),
   (27, 2), (29, 2), (3, 7), (13, 3), (7, 4),
   (3, 8), (24, 3), (7, 5), (3, 9), (27, 3),
   (29, 3), (13, 4), (3, 10), (7, 6), (3, 11),
   (24, 4), (13, 5), (3, 12), (27, 4), (29, 4),
   (7, 7), (3, 13), (3, 14), (13, 6), (7, 8),
   (24, 5), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 382 + 56 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     31, 97, 50, 47, 52, 51, 148, 53, 56, 149, 101, 54,
     165, 150, 55, 58, 151, 60, 59, 156, 61, 107, 112, 109,
     62, 113, 158, 63, 513, 114, 111, 116, 115, 180, 117, 120,
     181, 184, 118, 229, 182, 119, 122, 183, 124, 123, 188, 125,
     523, 189, 235, 126, 237, 190, 127, 404, 191, 312, 242, 239,
     244, 243, 406, 245]
  , [     248, 407, 316, 246, 412, 317, 247, 250, 365, 252, 251, 414,
     253, 557, 370, 367, 254, 371, 436, 255, 376, 437, 440, 374,
     485, 438, 375, 378, 439, 380, 379, 444, 381, 663, 445, 491,
     382, 493, 446, 383, 621, 447, 625, 498, 495, 500, 499, 623,
     501, 504, 692, 629, 502, 693, 696, 503, 506, 694, 508, 507,
     695, 509, 635, 700]
  , [     637, 510, 701, 747, 511, 749, 702, 639, 916, 703, 824, 754,
     751, 756, 755, 918, 757, 760, 919, 828, 758, 924, 829, 759,
     762, 877, 764, 763, 926, 765, 1158, 882, 879, 766, 883, 948,
     767, 888, 949, 952, 886, 997, 950, 887, 890, 951, 892, 891,
     956, 893, 1173, 957, 1003, 894, 1005, 958, 895, 1175, 959, 1083,
     1010, 1007, 1012, 1011]
  , [     1133, 1013, 1016, 1182, 1087, 1014, 1138, 1135, 1015, 1018, 1204, 1020,
     1019, 1205, 1021, 1142, 1253, 1206, 1022, 1146, 1207, 1023, 1147, 1212,
     1149, 1547, 1213, 1259, 1150, 1261, 1214, 1151, 1428, 1215, 1336, 1266,
     1263, 1268, 1267, 1430, 1269, 1272, 1431, 1340, 1270, 1436, 1341, 1271,
     1274, 1389, 1276, 1275, 1438, 1277, 1581, 1394, 1391, 1278, 1395, 1460,
     1279, 1400, 1461, 1464]
  , [     1398, 1509, 1462, 1399, 1402, 1463, 1404, 1403, 1468, 1405, 1687, 1469,
     1515, 1406, 1517, 1470, 1407, 1645, 1471, 1649, 1522, 1519, 1524, 1523,
     1647, 1525, 1528, 1716, 1653, 1526, 1717, 1720, 1527, 1530, 1718, 1532,
     1531, 1719, 1533, 1659, 1724, 1661, 1534, 1725, 1771, 1535, 1773, 1726,
     1663, 1940, 1727, 1848, 1778, 1775, 1780, 1779, 1942, 1781, 1784, 1943,
     1852, 1782, 1948, 1853]
  , [     1783, 1786, 1901, 1788, 1787, 1950, 1789]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 327,
    maskSum lsU (getMask i) = i + 56 := by decide

theorem M_ok : ∀ i ∈ Finset.range 327,
    maskSum lsU (getMask i) = i + 56 := by
  intro i hi
  have hi' : i < 327 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 56 ≤ n → n ≤ 382 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 56), ?_⟩
  have h := M_ok (n - 56) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 56 ≤ n → n + 56 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 56 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 56 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (56 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3713242729
