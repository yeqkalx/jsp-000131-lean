import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 12, 19, 21, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 12, 19, 21, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `447` entries for the `14` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·378 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3612192124

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 12, 19, 21, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 378

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (12, 1), (19, 1),
   (21, 1), (24, 1), (3, 3), (6, 2), (3, 4),
   (12, 2), (6, 3), (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (12, 1), (19, 1),
   (21, 1), (24, 1), (3, 3), (6, 2), (3, 4),
   (12, 2), (6, 3), (3, 5), (19, 2), (21, 2),
   (24, 2), (3, 6), (6, 4), (12, 3), (3, 7),
   (3, 8), (19, 3), (6, 5), (21, 3), (24, 3),
   (3, 9), (12, 4), (6, 6), (3, 10), (19, 4),
   (3, 11), (21, 4), (12, 5), (6, 7), (24, 4),
   (3, 12), (3, 13), (6, 8), (19, 5), (12, 6),
   (21, 5), (3, 14), (24, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 824 + 378 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     2767, 2046, 8208, 2789, 2047, 8209, 2790, 2685, 8210, 2791, 2686, 8211,
     2795, 2687, 8213, 2797, 2751, 8214, 2798, 2783, 8215, 2799, 2805, 8219,
     2925, 2806, 8221, 2926, 2807, 8222, 2927, 2811, 8223, 2991, 2813, 8245,
     3023, 2814, 8246, 3045, 2815, 8247, 3046, 2941, 8251, 3047, 2942, 8253,
     3051, 2943, 8254, 3053, 3007, 8255, 3054, 3039, 8287, 3055, 3061, 8309,
     3247, 3062, 8310, 3279]
  , [     3063, 8311, 3301, 3067, 8315, 3302, 3069, 8317, 3303, 3070, 8318, 3307,
     3071, 8319, 3309, 3263, 8383, 3310, 3295, 8415, 3311, 3317, 8437, 3437,
     3318, 8438, 3438, 3319, 8439, 3439, 3323, 8443, 3503, 3325, 8445, 3535,
     3326, 8446, 3557, 3327, 8447, 3558, 3453, 8573, 3559, 3454, 8574, 3563,
     3455, 8575, 3565, 3519, 8639, 3566, 3551, 8671, 3567, 3573, 8693, 3686,
     3574, 8694, 3687, 3575]
  , [     8695, 3691, 3579, 8699, 3693, 3581, 8701, 3694, 3582, 8702, 3695, 3583,
     8703, 3759, 3702, 8822, 3791, 3703, 8823, 3813, 3707, 8827, 3814, 3709,
     8829, 3815, 3710, 8830, 3819, 3711, 8831, 3821, 3775, 8895, 3822, 3807,
     8927, 3823, 3829, 8949, 3949, 3830, 8950, 3950, 3831, 8951, 3951, 3835,
     8955, 4015, 3837, 8957, 4047, 3838, 8958, 4069, 3839, 8959, 4070, 3965,
     9085, 4071, 3966, 9086]
  , [     4075, 3967, 9087, 4077, 4031, 9151, 4078, 4063, 9183, 4079, 4085, 9205,
     6063, 4086, 9206, 6095, 4087, 9207, 6117, 4091, 9211, 6118, 4093, 9213,
     6119, 4094, 9214, 6123, 4095, 9215, 6125, 6079, 9407, 6126, 6111, 9439,
     6127, 6133, 9461, 6765, 6134, 9462, 6766, 6135, 9463, 6767, 6139, 9467,
     6831, 6141, 9469, 6863, 6142, 9470, 6885, 6143, 9471, 6886, 6781, 9597,
     6887, 6782, 9598, 6891]
  , [     6783, 9599, 6893, 6847, 9663, 6894, 6879, 9695, 6895, 6901, 9717, 7021,
     6902, 9718, 7022, 6903, 9719, 7023, 6907, 9723, 7087, 6909, 9725, 7119,
     6910, 9726, 7141, 6911, 9727, 7142, 7037, 9846, 7143, 7038, 9847, 7147,
     7039, 9851, 7149, 7103, 9853, 7150, 7135, 9854, 7151, 7157, 9855, 7343,
     7158, 9919, 7375, 7159, 9951, 7397, 7163, 9973, 7398, 7165, 9974, 7399,
     7166, 9975, 7403, 7167]
  , [     9979, 7405, 7359, 9981, 7406, 7391, 9982, 7407, 7413, 9983, 7533, 7414,
     10109, 7534, 7415, 10110, 7535, 7419, 10111, 7599, 7421, 10175, 7631, 7422,
     10207, 7653, 7423, 10229, 7654, 7549, 10230, 7655, 7550, 10231, 7659, 7551,
     10235, 7661, 7615, 10237, 7662, 7647, 10238, 7663, 7669, 10239, 7782, 7670,
     10877, 7783, 7671, 10878, 7787, 7675, 10879, 7789, 7677, 10943, 7790, 7678,
     10975, 7791, 7679, 10997]
  , [     7855, 7798, 10998, 7887, 7799, 10999, 7909, 7803, 11003, 7910, 7805, 11005,
     7911, 7806, 11006, 7915, 7807, 11007, 7917, 7871, 11133, 7918, 7903, 11134,
     7919, 7925, 11135, 8045, 7926, 11199, 8046, 7927, 11231, 8047, 7931, 11253,
     8111, 7933, 11254, 8143, 7934, 11255, 8165, 7935, 11259, 8166, 8061, 11261,
     8167, 8062, 11262, 8171, 8063, 11263, 8173, 8127, 11455, 8174, 8159, 11487,
     8175, 8181, 11509]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 447,
    maskSum lsU (getMask i) = i + 378 := by decide

theorem M_ok : ∀ i ∈ Finset.range 447,
    maskSum lsU (getMask i) = i + 378 := by
  intro i hi
  have hi' : i < 447 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 378 ≤ n → n ≤ 824 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 378), ?_⟩
  have h := M_ok (n - 378) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 378 ≤ n → n + 378 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 378 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 378 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (378 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3612192124
