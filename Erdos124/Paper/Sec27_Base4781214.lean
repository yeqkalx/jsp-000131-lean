import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 12, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 12, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `317` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·131 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781214

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 12, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 131

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (12, 1), (14, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (12, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (12, 1), (14, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (12, 2),
   (14, 2), (4, 4), (7, 3), (8, 3), (4, 5),
   (12, 3), (7, 4), (14, 3), (4, 6), (8, 4),
   (4, 7), (7, 5), (12, 4), (8, 5), (14, 4),
   (4, 8), (7, 6), (12, 5), (4, 9), (8, 6),
   (14, 5), (7, 7), (4, 10), (8, 7), (12, 6),
   (4, 11), (7, 8), (14, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 447 + 131 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     209, 199, 204, 210, 212, 203, 205, 211, 213, 206, 229, 214,
     217, 207, 233, 215, 220, 231, 236, 219, 221, 235, 237, 222,
     245, 238, 406, 223, 249, 239, 407, 247, 252, 428, 411, 251,
     253, 429, 414, 254, 430, 549, 415, 255, 431, 553, 439, 444,
     551, 556, 443, 445, 555, 450, 446, 565, 558, 451, 447, 569,
     464, 454, 457, 572]
  , [     465, 455, 460, 466, 468, 459, 461, 467, 469, 462, 485, 470,
     473, 463, 489, 471, 476, 487, 492, 475, 477, 491, 493, 478,
     501, 494, 613, 479, 505, 495, 617, 503, 508, 615, 620, 507,
     509, 619, 621, 510, 629, 622, 662, 511, 633, 623, 663, 631,
     636, 684, 667, 635, 637, 685, 670, 638, 686, 1090, 671, 639,
     687, 1091, 695, 700]
  , [     1104, 1094, 699, 701, 1105, 706, 702, 1106, 1108, 707, 703, 1107,
     720, 710, 713, 1110, 721, 711, 716, 722, 724, 715, 717, 723,
     725, 718, 741, 726, 729, 719, 745, 727, 732, 743, 748, 731,
     733, 747, 749, 734, 757, 750, 918, 735, 761, 751, 919, 759,
     764, 940, 923, 763, 765, 941, 926, 766, 942, 1218, 927, 767,
     943, 1219, 951, 956]
  , [     1232, 1222, 955, 957, 1233, 962, 958, 1234, 1236, 963, 959, 1235,
     976, 966, 969, 1238, 977, 967, 972, 978, 980, 971, 973, 979,
     981, 974, 997, 982, 985, 975, 1001, 983, 988, 999, 1004, 987,
     989, 1003, 1005, 990, 1013, 1006, 1438, 991, 1017, 1007, 1439, 1015,
     1020, 1577, 1463, 1019, 1021, 1580, 1467, 1022, 1579, 1474, 1470, 1023,
     1582, 1475, 1471, 1593]
  , [     1488, 1478, 1481, 1596, 1489, 1479, 1484, 1490, 1492, 1483, 1485, 1491,
     1493, 1486, 1509, 1494, 1497, 1487, 1513, 1495, 1500, 1511, 1516, 1499,
     1501, 1515, 1517, 1502, 1525, 1518, 1637, 1503, 1529, 1519, 1641, 1527,
     1532, 1639, 1644, 1531, 1533, 1643, 1645, 1534, 1653, 1646, 1686, 1535,
     1657, 1647, 1687, 1655, 1660, 1708, 1691, 1659, 1661, 1709, 1694, 1662,
     1710]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 317,
    maskSum lsU (getMask i) = i + 131 := by decide

theorem M_ok : ∀ i ∈ Finset.range 317,
    maskSum lsU (getMask i) = i + 131 := by
  intro i hi
  have hi' : i < 317 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 131 ≤ n → n ≤ 447 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 131), ?_⟩
  have h := M_ok (n - 131) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 131 ≤ n → n + 131 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 131 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 131 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (131 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781214
