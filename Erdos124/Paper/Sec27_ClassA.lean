import Erdos124.Paper.Sec27_Criterion
import Erdos124.Paper.Sec27_Families

/-!
# Section 27: three more classes of tuples `D`

This file proves the `k = 1` case of Erdős 124 for three further infinite classes of tuples,
each obtained by instantiating `Erdos124.Paper.Criterion.eventually_of_seed_family_capacity`
with a small machine-verified seed and a finite margin check:

* `erdos124_of_contains_45678` — `D ⊇ {4, 5, 6, 7, 8}`, all elements `≥ 3`;
* `erdos124_of_contains_3567` — `D ⊇ {3, 5, 6, 7}`, all elements `≥ 3`;
* `erdos124_of_contains_3478` — `D ⊇ {3, 4, 7, 8}`, all elements `≥ 3`.

The data used are:

| `D₀` | `Y` | `E` | `W₀` | `C₀` | seed interval | check points |
| --- | --- | --- | --- | --- | --- | --- |
| `{4,5,6,7,8}` | `16` | `4` | `141` | `30` | `[4, 26]` | `16, 25, 36, 49, 64, 125, 140` |
| `{3,5,6,7}` | `49` | `30` | `550` | `118` | `[30, 88]` | `49, 81, 125, 216, 243, 343, 549` |
| `{3,4,7,8}` | `16` | `7` | `127` | `31` | `[7, 24]` | `16, 27, 49, 64, 81, 126` |

No `sorry`, `admit`, custom `axiom` or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124 Erdos124.Paper.Criterion

/-! ## A combined description of a label row -/

/-- `labelsBelow_eq_of_range` together with the evaluation of the capacity. -/
theorem labelsBelow_eq_of_range_sum {D : Finset ℕ} {k M J S : ℕ} {L : List (ℕ × ℕ)}
    (hJ : ∀ p, p.1 ∈ D → k ≤ p.2 → labelWeight p < M → p.2 < J) (hJM : J ≤ M + 1)
    (hL : (D ×ˢ Finset.range J).filter (fun p ↦ k ≤ p.2 ∧ labelWeight p < M) = L.toFinset)
    (hS : ∑ q ∈ L.toFinset, labelWeight q = S) :
    labelsBelow D k M = L.toFinset ∧ ∑ q ∈ labelsBelow D k M, labelWeight q = S := by
  have h : labelsBelow D k M = L.toFinset := (labelsBelow_eq_of_range hJ hJM).trans hL
  exact ⟨h, by rw [h, hS]⟩

/-! ## The class `D ⊇ {4, 5, 6, 7, 8}`, cutoff `k = 1` -/

/-- The fixed family. -/
def D45678 : Finset ℕ := {4, 5, 6, 7, 8}

theorem D45678_ge : ∀ d ∈ D45678, 2 ≤ d := by decide

theorem D45678_nonempty : D45678.Nonempty := by decide

theorem D45678_sigma : ∑ d ∈ D45678, (d - 1 : ℚ)⁻¹ = 153 / 140 := by
  unfold D45678
  norm_num

theorem D45678_B : ∑ d ∈ D45678, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 853 / 140 := by
  unfold D45678
  norm_num

theorem D45678_sigma_gt_one : 1 < ∑ d ∈ D45678, (d - 1 : ℚ)⁻¹ := by
  rw [D45678_sigma]
  norm_num

/-- Every label of `D45678` of weight `< 142` has exponent `< 5`. -/
theorem bound_45678 : ∀ p, p.1 ∈ D45678 → 1 ≤ p.2 → labelWeight p < 142 → p.2 < 5 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by simpa [D45678] using h1
  have h3' : a ^ b < 142 := h3
  rcases hD with rfl | rfl | rfl | rfl | rfl
  · by_contra h
    have hle : 4 ^ 5 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 5 = 1024 := by decide
    omega
  · by_contra h
    have hle : 5 ^ 5 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 5 ^ 5 = 3125 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 5 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 5 = 7776 := by decide
    omega
  · by_contra h
    have hle : 7 ^ 5 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 7 ^ 5 = 16807 := by decide
    omega
  · by_contra h
    have hle : 8 ^ 5 ≤ 8 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 8 ^ 5 = 32768 := by decide
    omega

/-- The label row of `D45678` below any cap `M ≤ 141`, described by an explicit list. -/
theorem labelsBelow_45678 (M S : ℕ) (L : List (ℕ × ℕ)) (hM : 4 ≤ M) (hM' : M ≤ 141)
    (hL : (D45678 ×ˢ Finset.range 5).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) = L.toFinset)
    (hS : ∑ q ∈ L.toFinset, labelWeight q = S) :
    labelsBelow D45678 1 M = L.toFinset ∧ ∑ q ∈ labelsBelow D45678 1 M, labelWeight q = S :=
  labelsBelow_eq_of_range_sum
    (fun p hp1 hp2 hp3 ↦ bound_45678 p hp1 hp2 (by omega)) (by omega) hL hS

def L45678_16 : List (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1)]

def L45678_25 : List (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2)]

def L45678_36 : List (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2)]

def L45678_49 : List (ℕ × ℕ) :=
  [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2)]

def L45678_64 : List (ℕ × ℕ) :=
  [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2), (7, 2)]

def L45678_125 : List (ℕ × ℕ) :=
  [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2), (7, 2), (4, 3), (8, 2)]

def L45678_141 : List (ℕ × ℕ) :=
  [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2), (7, 2), (4, 3), (8, 2), (5, 3)]

theorem labelsBelow_D45678_16 : labelsBelow D45678 1 16 = L45678_16.toFinset :=
  (labelsBelow_45678 16 30 L45678_16 (by decide) (by decide) (by decide) (by decide)).1

theorem S_45678_16 : ∑ q ∈ labelsBelow D45678 1 16, labelWeight q = 30 :=
  (labelsBelow_45678 16 30 L45678_16 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_25 : ∑ q ∈ labelsBelow D45678 1 25, labelWeight q = 46 :=
  (labelsBelow_45678 25 46 L45678_25 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_36 : ∑ q ∈ labelsBelow D45678 1 36, labelWeight q = 71 :=
  (labelsBelow_45678 36 71 L45678_36 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_49 : ∑ q ∈ labelsBelow D45678 1 49, labelWeight q = 107 :=
  (labelsBelow_45678 49 107 L45678_49 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_64 : ∑ q ∈ labelsBelow D45678 1 64, labelWeight q = 156 :=
  (labelsBelow_45678 64 156 L45678_64 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_125 : ∑ q ∈ labelsBelow D45678 1 125, labelWeight q = 284 :=
  (labelsBelow_45678 125 284 L45678_125 (by decide) (by decide) (by decide) (by decide)).2

theorem S_45678_140 : ∑ q ∈ labelsBelow D45678 1 140, labelWeight q = 409 :=
  (labelsBelow_45678 140 409 L45678_141 (by decide) (by decide) (by decide) (by decide)).2

theorem labelsBelow_D45678_141 : labelsBelow D45678 1 141 = L45678_141.toFinset :=
  (labelsBelow_45678 141 409 L45678_141 (by decide) (by decide) (by decide) (by decide)).1

theorem image_45678 : Finset.image labelWeight L45678_141.toFinset =
    {4, 5, 6, 7, 8, 16, 25, 36, 49, 64, 125} := by decide

/-- The subset sums of the labels below `16` contain `[4, 26]`. -/
theorem seed_45678_wit : ∀ n ∈ Finset.Icc 4 (∑ q ∈ labelsBelow D45678 1 16, labelWeight q - 4),
    ∃ u ∈ (labelsBelow D45678 1 16).powerset, ∑ q ∈ u, labelWeight q = n := by
  rw [S_45678_16, labelsBelow_D45678_16]
  decide

theorem seed_45678 : ∀ n, 4 ≤ n → n + 4 ≤ ∑ q ∈ labelsBelow D45678 1 16, labelWeight q →
    ∃ u ⊆ labelsBelow D45678 1 16, ∑ q ∈ u, labelWeight q = n :=
  cover_of_powerset_witness labelWeight (labelsBelow D45678 1 16) 4 seed_45678_wit

theorem threshold_45678 :
    (∑ d ∈ D45678, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (4 : ℚ) - 1 ≤
      (141 : ℚ) * ((∑ d ∈ D45678, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [D45678_B, D45678_sigma]
  norm_num

theorem hfin_45678 : ∀ w : ℕ, 16 ≤ w → w < 141 →
    (w = 16 ∨ w + 1 = 141 ∨ ∃ q ∈ labelsBelow D45678 1 141, labelWeight q = w) →
    w + 2 * 4 ≤ (∑ q ∈ labelsBelow D45678 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 h
  have key : w = 16 ∨ w = 25 ∨ w = 36 ∨ w = 49 ∨ w = 64 ∨ w = 125 ∨ w = 140 := by
    rcases h with rfl | hw | ⟨q, hq, hqw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · have hmem : w ∈ Finset.image labelWeight L45678_141.toFinset := by
        rw [← labelsBelow_D45678_141]
        exact Finset.mem_image.mpr ⟨q, hq, hqw⟩
      rw [image_45678] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [S_45678_16]; omega
  · rw [S_45678_25]; omega
  · rw [S_45678_36]; omega
  · rw [S_45678_49]; omega
  · rw [S_45678_64]; omega
  · rw [S_45678_125]; omega
  · rw [S_45678_140]; omega

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {4, 5, 6, 7, 8}` with all elements
`≥ 3`.** -/
theorem erdos124_of_contains_45678 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 7, 8} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  have hsub' : D45678 ⊆ D := hsub
  refine eventually_of_seed_family_capacity
    (fun d hd ↦ by have := hD d hd; omega) D45678_ge hsub' D45678_nonempty 1 4 16 141
    (by rw [S_45678_16]; omega) seed_45678 (by rw [S_45678_16]; omega)
    D45678_sigma_gt_one (by decide) threshold_45678 hfin_45678

/-! ## The class `D ⊇ {3, 5, 6, 7}`, cutoff `k = 1` -/

/-- The fixed family. -/
def D3567 : Finset ℕ := {3, 5, 6, 7}

theorem D3567_ge : ∀ d ∈ D3567, 2 ≤ d := by decide

theorem D3567_nonempty : D3567.Nonempty := by decide

theorem D3567_sigma : ∑ d ∈ D3567, (d - 1 : ℚ)⁻¹ = 67 / 60 := by
  unfold D3567
  norm_num

theorem D3567_B : ∑ d ∈ D3567, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 307 / 60 := by
  unfold D3567
  norm_num

theorem D3567_sigma_gt_one : 1 < ∑ d ∈ D3567, (d - 1 : ℚ)⁻¹ := by
  rw [D3567_sigma]
  norm_num

/-- Every label of `D3567` of weight `< 551` has exponent `< 6`. -/
theorem bound_3567 : ∀ p, p.1 ∈ D3567 → 1 ≤ p.2 → labelWeight p < 551 → p.2 < 6 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by simpa [D3567] using h1
  have h3' : a ^ b < 551 := h3
  rcases hD with rfl | rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 6 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 6 = 729 := by decide
    omega
  · by_contra h
    have hle : 5 ^ 6 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 5 ^ 6 = 15625 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 6 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 6 = 46656 := by decide
    omega
  · by_contra h
    have hle : 7 ^ 6 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 7 ^ 6 = 117649 := by decide
    omega

/-- The label row of `D3567` below any cap `M ≤ 550`, described by an explicit list. -/
theorem labelsBelow_3567 (M S : ℕ) (L : List (ℕ × ℕ)) (hM : 5 ≤ M) (hM' : M ≤ 550)
    (hL : (D3567 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) = L.toFinset)
    (hS : ∑ q ∈ L.toFinset, labelWeight q = S) :
    labelsBelow D3567 1 M = L.toFinset ∧ ∑ q ∈ labelsBelow D3567 1 M, labelWeight q = S :=
  labelsBelow_eq_of_range_sum
    (fun p hp1 hp2 hp3 ↦ bound_3567 p hp1 hp2 (by omega)) (by omega) hL hS

def L3567_49 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2)]

def L3567_81 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2)]

def L3567_125 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2), (3, 4)]

def L3567_216 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2), (3, 4), (5, 3)]

def L3567_243 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2), (3, 4), (5, 3), (6, 3)]

def L3567_343 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2), (3, 4), (5, 3), (6, 3),
   (3, 5)]

def L3567_550 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (6, 1), (7, 1), (3, 2), (5, 2), (3, 3), (6, 2), (7, 2), (3, 4), (5, 3), (6, 3),
   (3, 5), (7, 3)]

theorem labelsBelow_D3567_49 : labelsBelow D3567 1 49 = L3567_49.toFinset :=
  (labelsBelow_3567 49 118 L3567_49 (by decide) (by decide) (by decide) (by decide)).1

theorem S_3567_49 : ∑ q ∈ labelsBelow D3567 1 49, labelWeight q = 118 :=
  (labelsBelow_3567 49 118 L3567_49 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_81 : ∑ q ∈ labelsBelow D3567 1 81, labelWeight q = 167 :=
  (labelsBelow_3567 81 167 L3567_81 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_125 : ∑ q ∈ labelsBelow D3567 1 125, labelWeight q = 248 :=
  (labelsBelow_3567 125 248 L3567_125 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_216 : ∑ q ∈ labelsBelow D3567 1 216, labelWeight q = 373 :=
  (labelsBelow_3567 216 373 L3567_216 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_243 : ∑ q ∈ labelsBelow D3567 1 243, labelWeight q = 589 :=
  (labelsBelow_3567 243 589 L3567_243 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_343 : ∑ q ∈ labelsBelow D3567 1 343, labelWeight q = 832 :=
  (labelsBelow_3567 343 832 L3567_343 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3567_549 : ∑ q ∈ labelsBelow D3567 1 549, labelWeight q = 1175 :=
  (labelsBelow_3567 549 1175 L3567_550 (by decide) (by decide) (by decide) (by decide)).2

theorem labelsBelow_D3567_550 : labelsBelow D3567 1 550 = L3567_550.toFinset :=
  (labelsBelow_3567 550 1175 L3567_550 (by decide) (by decide) (by decide) (by decide)).1

theorem image_3567 : Finset.image labelWeight L3567_550.toFinset =
    {3, 5, 6, 7, 9, 25, 27, 36, 49, 81, 125, 216, 243, 343} := by decide

/-- The six labels of weight `3, 5, 6, 7, 25, 36`. -/
def seedSet3567 : Finset (ℕ × ℕ) := {(3, 1), (5, 1), (6, 1), (7, 1), (5, 2), (6, 2)}

theorem seed_3567_sub : ∀ n ∈ Finset.Icc 30 52,
    ∃ u ∈ seedSet3567.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem covers_3567_1 : ∀ n, 30 ≤ n → n ≤ 52 →
    ∃ u ⊆ seedSet3567, ∑ q ∈ u, labelWeight q = n := by
  intro n h1 h2
  obtain ⟨u, hu, hsum⟩ := seed_3567_sub n (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  exact ⟨u, Finset.mem_powerset.mp hu, hsum⟩

theorem covers_3567_2 : ∀ n, 30 ≤ n → n ≤ 61 →
    ∃ u ⊆ insert (3, 2) seedSet3567, ∑ q ∈ u, labelWeight q = n := by
  intro n h1 h2
  have h9 : labelWeight (3, 2) = 9 := by decide
  exact cover_insert labelWeight seedSet3567 30 52 covers_3567_1 (by decide) (by decide)
    n h1 (by rw [h9]; omega)

theorem covers_3567_3 : ∀ n, 30 ≤ n → n ≤ 88 →
    ∃ u ⊆ insert (3, 3) (insert (3, 2) seedSet3567), ∑ q ∈ u, labelWeight q = n := by
  intro n h1 h2
  have h27 : labelWeight (3, 3) = 27 := by decide
  exact cover_insert labelWeight (insert (3, 2) seedSet3567) 30 61 covers_3567_2 (by decide)
    (by decide) n h1 (by rw [h27]; omega)

/-- The subset sums of the labels below `49` contain `[30, 88]`. -/
theorem seed_3567 : ∀ n, 30 ≤ n → n + 30 ≤ ∑ q ∈ labelsBelow D3567 1 49, labelWeight q →
    ∃ u ⊆ labelsBelow D3567 1 49, ∑ q ∈ u, labelWeight q = n := by
  intro n hn1 hn2
  rw [S_3567_49] at hn2
  obtain ⟨u, hu, hsum⟩ := covers_3567_3 n hn1 (by omega)
  refine ⟨u, hu.trans ?_, hsum⟩
  rw [labelsBelow_D3567_49]
  decide

theorem threshold_3567 :
    (∑ d ∈ D3567, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (30 : ℚ) - 1 ≤
      (550 : ℚ) * ((∑ d ∈ D3567, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [D3567_B, D3567_sigma]
  norm_num

theorem hfin_3567 : ∀ w : ℕ, 49 ≤ w → w < 550 →
    (w = 49 ∨ w + 1 = 550 ∨ ∃ q ∈ labelsBelow D3567 1 550, labelWeight q = w) →
    w + 2 * 30 ≤ (∑ q ∈ labelsBelow D3567 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 h
  have key : w = 49 ∨ w = 81 ∨ w = 125 ∨ w = 216 ∨ w = 243 ∨ w = 343 ∨ w = 549 := by
    rcases h with rfl | hw | ⟨q, hq, hqw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · have hmem : w ∈ Finset.image labelWeight L3567_550.toFinset := by
        rw [← labelsBelow_D3567_550]
        exact Finset.mem_image.mpr ⟨q, hq, hqw⟩
      rw [image_3567] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [S_3567_49]; omega
  · rw [S_3567_81]; omega
  · rw [S_3567_125]; omega
  · rw [S_3567_216]; omega
  · rw [S_3567_243]; omega
  · rw [S_3567_343]; omega
  · rw [S_3567_549]; omega

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {3, 5, 6, 7}` with all elements
`≥ 3`.** -/
theorem erdos124_of_contains_3567 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 6, 7} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  have hsub' : D3567 ⊆ D := hsub
  refine eventually_of_seed_family_capacity
    (fun d hd ↦ by have := hD d hd; omega) D3567_ge hsub' D3567_nonempty 1 30 49 550
    (by rw [S_3567_49]; omega) seed_3567 (by rw [S_3567_49]; omega)
    D3567_sigma_gt_one (by decide) threshold_3567 hfin_3567

/-! ## The class `D ⊇ {3, 4, 7, 8}`, cutoff `k = 1` -/

/-- The fixed family. -/
def D3478 : Finset ℕ := {3, 4, 7, 8}

theorem D3478_ge : ∀ d ∈ D3478, 2 ≤ d := by decide

theorem D3478_nonempty : D3478.Nonempty := by decide

theorem D3478_sigma : ∑ d ∈ D3478, (d - 1 : ℚ)⁻¹ = 8 / 7 := by
  unfold D3478
  norm_num

theorem D3478_B : ∑ d ∈ D3478, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 36 / 7 := by
  unfold D3478
  norm_num

theorem D3478_sigma_gt_one : 1 < ∑ d ∈ D3478, (d - 1 : ℚ)⁻¹ := by
  rw [D3478_sigma]
  norm_num

/-- Every label of `D3478` of weight `< 128` has exponent `< 5`. -/
theorem bound_3478 : ∀ p, p.1 ∈ D3478 → 1 ≤ p.2 → labelWeight p < 128 → p.2 < 5 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 7 ∨ a = 8 := by simpa [D3478] using h1
  have h3' : a ^ b < 128 := h3
  rcases hD with rfl | rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 5 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 5 = 243 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 5 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 5 = 1024 := by decide
    omega
  · by_contra h
    have hle : 7 ^ 5 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 7 ^ 5 = 16807 := by decide
    omega
  · by_contra h
    have hle : 8 ^ 5 ≤ 8 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 8 ^ 5 = 32768 := by decide
    omega

/-- The label row of `D3478` below any cap `M ≤ 127`, described by an explicit list. -/
theorem labelsBelow_3478 (M S : ℕ) (L : List (ℕ × ℕ)) (hM : 4 ≤ M) (hM' : M ≤ 127)
    (hL : (D3478 ×ˢ Finset.range 5).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) = L.toFinset)
    (hS : ∑ q ∈ L.toFinset, labelWeight q = S) :
    labelsBelow D3478 1 M = L.toFinset ∧ ∑ q ∈ labelsBelow D3478 1 M, labelWeight q = S :=
  labelsBelow_eq_of_range_sum
    (fun p hp1 hp2 hp3 ↦ bound_3478 p hp1 hp2 (by omega)) (by omega) hL hS

def L3478_16 : List (ℕ × ℕ) := [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2)]

def L3478_27 : List (ℕ × ℕ) := [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2), (4, 2)]

def L3478_49 : List (ℕ × ℕ) := [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2), (4, 2), (3, 3)]

def L3478_64 : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2), (4, 2), (3, 3), (7, 2)]

def L3478_81 : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2), (4, 2), (3, 3), (7, 2), (4, 3), (8, 2)]

def L3478_127 : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (7, 1), (8, 1), (3, 2), (4, 2), (3, 3), (7, 2), (4, 3), (8, 2), (3, 4)]

theorem labelsBelow_D3478_16 : labelsBelow D3478 1 16 = L3478_16.toFinset :=
  (labelsBelow_3478 16 31 L3478_16 (by decide) (by decide) (by decide) (by decide)).1

theorem S_3478_16 : ∑ q ∈ labelsBelow D3478 1 16, labelWeight q = 31 :=
  (labelsBelow_3478 16 31 L3478_16 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3478_27 : ∑ q ∈ labelsBelow D3478 1 27, labelWeight q = 47 :=
  (labelsBelow_3478 27 47 L3478_27 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3478_49 : ∑ q ∈ labelsBelow D3478 1 49, labelWeight q = 74 :=
  (labelsBelow_3478 49 74 L3478_49 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3478_64 : ∑ q ∈ labelsBelow D3478 1 64, labelWeight q = 123 :=
  (labelsBelow_3478 64 123 L3478_64 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3478_81 : ∑ q ∈ labelsBelow D3478 1 81, labelWeight q = 251 :=
  (labelsBelow_3478 81 251 L3478_81 (by decide) (by decide) (by decide) (by decide)).2

theorem S_3478_126 : ∑ q ∈ labelsBelow D3478 1 126, labelWeight q = 332 :=
  (labelsBelow_3478 126 332 L3478_127 (by decide) (by decide) (by decide) (by decide)).2

theorem labelsBelow_D3478_127 : labelsBelow D3478 1 127 = L3478_127.toFinset :=
  (labelsBelow_3478 127 332 L3478_127 (by decide) (by decide) (by decide) (by decide)).1

theorem image_3478 : Finset.image labelWeight L3478_127.toFinset =
    {3, 4, 7, 8, 9, 16, 27, 49, 64, 81} := by decide

/-- The subset sums of the labels below `16` contain `[7, 24]`. -/
theorem seed_3478_wit : ∀ n ∈ Finset.Icc 7 (∑ q ∈ labelsBelow D3478 1 16, labelWeight q - 7),
    ∃ u ∈ (labelsBelow D3478 1 16).powerset, ∑ q ∈ u, labelWeight q = n := by
  rw [S_3478_16, labelsBelow_D3478_16]
  decide

theorem seed_3478 : ∀ n, 7 ≤ n → n + 7 ≤ ∑ q ∈ labelsBelow D3478 1 16, labelWeight q →
    ∃ u ⊆ labelsBelow D3478 1 16, ∑ q ∈ u, labelWeight q = n :=
  cover_of_powerset_witness labelWeight (labelsBelow D3478 1 16) 7 seed_3478_wit

theorem threshold_3478 :
    (∑ d ∈ D3478, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (7 : ℚ) - 1 ≤
      (127 : ℚ) * ((∑ d ∈ D3478, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [D3478_B, D3478_sigma]
  norm_num

theorem hfin_3478 : ∀ w : ℕ, 16 ≤ w → w < 127 →
    (w = 16 ∨ w + 1 = 127 ∨ ∃ q ∈ labelsBelow D3478 1 127, labelWeight q = w) →
    w + 2 * 7 ≤ (∑ q ∈ labelsBelow D3478 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 h
  have key : w = 16 ∨ w = 27 ∨ w = 49 ∨ w = 64 ∨ w = 81 ∨ w = 126 := by
    rcases h with rfl | hw | ⟨q, hq, hqw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    · have hmem : w ∈ Finset.image labelWeight L3478_127.toFinset := by
        rw [← labelsBelow_D3478_127]
        exact Finset.mem_image.mpr ⟨q, hq, hqw⟩
      rw [image_3478] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [S_3478_16]; omega
  · rw [S_3478_27]; omega
  · rw [S_3478_49]; omega
  · rw [S_3478_64]; omega
  · rw [S_3478_81]; omega
  · rw [S_3478_126]; omega

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {3, 4, 7, 8}` with all elements
`≥ 3`.** -/
theorem erdos124_of_contains_3478 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 7, 8} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  have hsub' : D3478 ⊆ D := hsub
  refine eventually_of_seed_family_capacity
    (fun d hd ↦ by have := hD d hd; omega) D3478_ge hsub' D3478_nonempty 1 7 16 127
    (by rw [S_3478_16]; omega) seed_3478 (by rw [S_3478_16]; omega)
    D3478_sigma_gt_one (by decide) threshold_3478 hfin_3478

end Erdos124.Paper
