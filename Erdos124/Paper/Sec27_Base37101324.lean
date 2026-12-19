import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 13, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 13, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `317` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·88 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101324

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 13, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 88

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (13, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (13, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (13, 2), (3, 5), (7, 3), (24, 2), (3, 6),
   (10, 3), (3, 7), (13, 3), (7, 4), (3, 8),
   (10, 4), (24, 3), (7, 5), (3, 9), (13, 4),
   (3, 10), (10, 5), (7, 6), (3, 11), (24, 4),
   (13, 5), (3, 12), (7, 7), (10, 6), (3, 13),
   (3, 14), (13, 6), (7, 8), (24, 5), (10, 7),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 404 + 88 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     158, 166, 126, 159, 167, 127, 265, 173, 179, 262, 181, 174,
     224, 213, 175, 186, 275, 183, 187, 226, 189, 219, 227, 221,
     190, 233, 283, 191, 230, 234, 223, 231, 235, 294, 237, 243,
     295, 245, 238, 301, 307, 239, 250, 302, 247, 251, 303, 253,
     549, 311, 315, 254, 317, 347, 255, 349, 318, 361, 390, 319,
     358, 362, 351, 359]
  , [     363, 403, 365, 371, 398, 373, 366, 399, 410, 367, 378, 411,
     375, 379, 421, 381, 618, 414, 422, 382, 415, 423, 383, 654,
     429, 435, 655, 437, 430, 480, 469, 431, 442, 677, 439, 443,
     482, 445, 475, 483, 477, 446, 489, 685, 447, 486, 490, 479,
     487, 491, 687, 493, 499, 695, 501, 494, 701, 731, 495, 506,
     702, 503, 507, 703]
  , [     509, 746, 735, 743, 510, 806, 749, 511, 807, 757, 750, 813,
     819, 751, 762, 814, 759, 763, 815, 765, 1126, 823, 827, 766,
     829, 859, 767, 861, 830, 873, 902, 831, 870, 874, 863, 871,
     875, 915, 877, 883, 910, 885, 878, 911, 922, 879, 890, 923,
     887, 891, 933, 893, 1198, 926, 934, 894, 927, 935, 895, 1211,
     941, 947, 1243, 949]
  , [     942, 992, 981, 943, 954, 1254, 951, 955, 994, 957, 987, 995,
     989, 958, 1001, 1262, 959, 998, 1002, 991, 999, 1003, 1275, 1005,
     1011, 1573, 1013, 1006, 1278, 1341, 1007, 1018, 1373, 1015, 1019, 1414,
     1021, 1382, 1386, 1375, 1022, 1387, 1427, 1023, 1395, 1422, 1397, 1390,
     1423, 1434, 1391, 1402, 1435, 1399, 1403, 1445, 1405, 1642, 1438, 1446,
     1406, 1439, 1447, 1407]
  , [     1678, 1453, 1459, 1679, 1461, 1454, 1504, 1493, 1455, 1466, 1701, 1463,
     1467, 1506, 1469, 1499, 1507, 1501, 1470, 1513, 1709, 1471, 1510, 1514,
     1503, 1511, 1515, 1711, 1517, 1523, 1719, 1525, 1518, 1725, 1755, 1519,
     1530, 1726, 1527, 1531, 1727, 1533, 1770, 1759, 1767, 1534, 1830, 1773,
     1535, 1831, 1781, 1774, 1837, 1843, 1775, 1786, 1838, 1783, 1787, 1839,
     1789]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 317,
    maskSum lsU (getMask i) = i + 88 := by decide

theorem M_ok : ∀ i ∈ Finset.range 317,
    maskSum lsU (getMask i) = i + 88 := by
  intro i hi
  have hi' : i < 317 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 88 ≤ n → n ≤ 404 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base37101324
