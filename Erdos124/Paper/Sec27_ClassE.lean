import Erdos124.Paper.Sec27_Criterion
import Erdos124.Paper.Sec27_Families

/-!
# Section 27, class E: five more whole classes of tuples

This file instantiates the seed-plus-margin criterion
`Erdos124.Paper.Criterion.eventually_of_seed_family_capacity` with cutoff `k = 1` for five
different seed tuples `D₀`, each giving the `k = 1` case of Erdős 124 for **every** tuple `D`
whose elements are `≥ 3` and which contains `D₀`:

| theorem | `D₀` | `Y` | `E` | `W₀` |
| --- | --- | --- | --- | --- |
| `erdos124_of_contains_46781011` | `{4, 6, 7, 8, 10, 11}` | `16` | `10` | `483` |
| `erdos124_of_contains_367911` | `{3, 6, 7, 9, 11}` | `16` | `9` | `252` |
| `erdos124_of_contains_45789` | `{4, 5, 7, 8, 9}` | `25` | `11` | `1513` |
| `erdos124_of_contains_3671011` | `{3, 6, 7, 10, 11}` | `16` | `9` | `297` |
| `erdos124_of_contains_368910` | `{3, 6, 8, 9, 10}` | `16` | `8` | `267` |

All five seeds are tiny (six labels below the cap `Y`), so the cap cover is a single `decide` over
the powerset of the seed labels.  The finite part of the margin obligation is discharged by the
generic lemma `hfin_of_points`, after rewriting each label row to a truncated product
`D₀ ×ˢ Finset.range J` (`labelsBelow_trunc`).

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassE

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Criterion

/-! ## Generic helpers -/

/-- **Truncated description of a label row.**  If every `d ∈ D₀` satisfies `M ≤ d ^ J`, then every
label of weight `< M` has exponent `< J`, so the row below `M` is already described by the finite
product `D₀ ×ˢ Finset.range J`. -/
theorem labelsBelow_trunc {D₀ : Finset ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d) {M J : ℕ}
    (hpow : ∀ d ∈ D₀, M ≤ d ^ J) (hJM : J ≤ M + 1) :
    labelsBelow D₀ 1 M =
      (D₀ ×ˢ Finset.range J).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) := by
  refine labelsBelow_eq_of_range (fun p h1 _ h3 ↦ ?_) hJM
  by_contra h
  have hle : p.1 ^ J ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := hD₀ p.1 h1; omega) (by omega)
  have hM : M ≤ p.1 ^ J := hpow p.1 h1
  simp only [labelWeight] at h3
  omega

/-- **The margin at one cap.**  Once the row below `M` is truncated, the margin at `M` is pure
arithmetic. -/
theorem margin_at {D₀ : Finset ℕ} {E M J S : ℕ}
    (htrunc : labelsBelow D₀ 1 M =
      (D₀ ×ˢ Finset.range J).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M))
    (hS : ∑ q ∈ (D₀ ×ˢ Finset.range J).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M),
      labelWeight q = S) (h : M + 2 * E ≤ S + 1) :
    M + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 M, labelWeight q) + 1 := by
  rw [htrunc, hS]
  exact h

/-- **The finite margin obligation from a list of check points.** -/
theorem hfin_of_points {D₀ : Finset ℕ} {E Y W₀ : ℕ} (pts : List ℕ)
    (hY : Y ∈ pts) (hW : W₀ - 1 ∈ pts)
    (hcap : ∀ w ∈ pts, w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 w, labelWeight q) + 1)
    (hw : ∀ q ∈ labelsBelow D₀ 1 W₀, Y ≤ labelWeight q → labelWeight q < W₀ →
      labelWeight q ∈ pts) :
    ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ 1 W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 h
  rcases h with rfl | h1 | ⟨q, hq, hqw⟩
  · exact hcap _ hY
  · have hw' : w = W₀ - 1 := by omega
    subst hw'
    exact hcap _ hW
  · have hmem : labelWeight q ∈ pts := hw q hq (by omega) (by omega)
    rw [hqw] at hmem
    exact hcap w hmem

/-- **The cap cover from an explicit list of seed labels.** -/
theorem seed_of_list {D₀ : Finset ℕ} {E Y : ℕ} {L : List (ℕ × ℕ)}
    (hL : labelsBelow D₀ 1 Y = L.toFinset)
    (hwit : ∀ n ∈ Finset.Icc E (∑ q ∈ L.toFinset, labelWeight q - E),
      ∃ u ∈ L.toFinset.powerset, ∑ q ∈ u, labelWeight q = n) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ 1 Y, ∑ q ∈ u, labelWeight q = n := by
  rw [hL]
  exact cover_of_powerset_witness labelWeight L.toFinset E hwit

/-- **The packaged class theorem.**  All the numeric obligations are stated on the explicit seed
list `L`. -/
theorem class_of_data {D₀ D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hD₀ : ∀ d ∈ D₀, 2 ≤ d)
    (hsub : D₀ ⊆ D) (hne : D₀.Nonempty) {E Y W₀ : ℕ} {L : List (ℕ × ℕ)}
    (hL : labelsBelow D₀ 1 Y = L.toFinset)
    (hwit : ∀ n ∈ Finset.Icc E (∑ q ∈ L.toFinset, labelWeight q - E),
      ∃ u ∈ L.toFinset.powerset, ∑ q ∈ u, labelWeight q = n)
    (hE : E ≤ ∑ q ∈ L.toFinset, labelWeight q)
    (hgap : Y + 2 * E ≤ (∑ q ∈ L.toFinset, labelWeight q) + 2)
    (hσ : 1 < ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) (hW₁ : 1 ≤ W₀)
    (hW₀ : (∑ d ∈ D₀, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) - 1))
    (hfin : ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ 1 W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 w, labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine eventually_of_seed_family_capacity hD hD₀ hsub hne 1 E Y W₀ ?_ ?_ ?_ hσ hW₁ hW₀ hfin
  · rw [hL]; exact hE
  · exact seed_of_list hL hwit
  · rw [hL]; exact hgap

/-! ## Class 1: every tuple containing `{4, 6, 7, 8, 10, 11}` -/

/-- The seed tuple. -/
def DE1 : Finset ℕ := {4, 6, 7, 8, 10, 11}

/-- The labels of `DE1` below the cap `16`. -/
def LE1 : List (ℕ × ℕ) := [(4, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 1)]

/-- The check points on `[16, 483)`. -/
def ptsDE1 : List ℕ := [16, 36, 49, 64, 100, 121, 216, 256, 343, 482]

theorem DE1_ge : ∀ d ∈ DE1, 2 ≤ d := by decide

theorem DE1_nonempty : DE1.Nonempty := by decide

theorem DE1_sigma : ∑ d ∈ DE1, (d - 1 : ℚ)⁻¹ = 332 / 315 := by
  unfold DE1
  norm_num

theorem DE1_B : ∑ d ∈ DE1, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2222 / 315 := by
  unfold DE1
  norm_num

theorem DE1_sigma_gt_one : 1 < ∑ d ∈ DE1, (d - 1 : ℚ)⁻¹ := by
  rw [DE1_sigma]
  norm_num

theorem DE1_pow : ∀ d ∈ DE1, 483 ≤ d ^ 5 := by decide

theorem trunc_DE1 (M : ℕ) (hM₁ : 5 ≤ M) (hM : M ≤ 483) :
    labelsBelow DE1 1 M = (DE1 ×ˢ Finset.range 5).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_trunc DE1_ge (fun d hd ↦ le_trans hM (DE1_pow d hd)) (by omega)

theorem labelsBelow_DE1_16 : labelsBelow DE1 1 16 = LE1.toFinset :=
  (trunc_DE1 16 (by decide) (by decide)).trans (by decide)

theorem seed_DE1_wit : ∀ n ∈ Finset.Icc 10 (∑ q ∈ LE1.toFinset, labelWeight q - 10),
    ∃ u ∈ LE1.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem E_DE1 : 10 ≤ ∑ q ∈ LE1.toFinset, labelWeight q := by decide

theorem gap_DE1 : 16 + 2 * 10 ≤ (∑ q ∈ LE1.toFinset, labelWeight q) + 2 := by decide

theorem W0_DE1 :
    (∑ d ∈ DE1, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (10 : ℚ) - 1 ≤
      (483 : ℚ) * ((∑ d ∈ DE1, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [DE1_B, DE1_sigma]
  norm_num

theorem weights_DE1 : ∀ q ∈ labelsBelow DE1 1 483, 16 ≤ labelWeight q → labelWeight q < 483 →
    labelWeight q ∈ ptsDE1 := by
  rw [trunc_DE1 483 (by decide) le_rfl]
  decide

theorem hcap_DE1 : ∀ w ∈ ptsDE1,
    w + 2 * 10 ≤ (∑ q ∈ labelsBelow DE1 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [ptsDE1, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact margin_at (S := 46) (trunc_DE1 16 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 62) (trunc_DE1 36 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 98) (trunc_DE1 49 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 147) (trunc_DE1 64 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 275) (trunc_DE1 100 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 375) (trunc_DE1 121 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 496) (trunc_DE1 216 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 712) (trunc_DE1 256 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 968) (trunc_DE1 343 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 1311) (trunc_DE1 482 (by decide) (by decide)) (by decide) (by decide)

theorem hfin_DE1 : ∀ w : ℕ, 16 ≤ w → w < 483 →
    (w = 16 ∨ w + 1 = 483 ∨ ∃ q ∈ labelsBelow DE1 1 483, labelWeight q = w) →
    w + 2 * 10 ≤ (∑ q ∈ labelsBelow DE1 1 w, labelWeight q) + 1 :=
  hfin_of_points ptsDE1 (by decide) (by decide) hcap_DE1 weights_DE1

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 6, 7, 8, 10, 11}`.** -/
theorem erdos124_of_contains_46781011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 6, 7, 8, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  class_of_data (fun d hd ↦ by have := hD d hd; omega) DE1_ge hsub DE1_nonempty
    labelsBelow_DE1_16 seed_DE1_wit E_DE1 gap_DE1 DE1_sigma_gt_one (by decide) W0_DE1 hfin_DE1

/-! ## Class 2: every tuple containing `{3, 6, 7, 9, 11}` -/

/-- The seed tuple. -/
def DE2 : Finset ℕ := {3, 6, 7, 9, 11}

/-- The labels of `DE2` below the cap `16`.  The weight `9` occurs twice. -/
def LE2 : List (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (7, 1), (9, 1), (11, 1)]

/-- The check points on `[16, 252)`. -/
def ptsDE2 : List ℕ := [16, 27, 36, 49, 81, 121, 216, 243, 251]

theorem DE2_ge : ∀ d ∈ DE2, 2 ≤ d := by decide

theorem DE2_nonempty : DE2.Nonempty := by decide

theorem DE2_sigma : ∑ d ∈ DE2, (d - 1 : ℚ)⁻¹ = 131 / 120 := by
  unfold DE2
  norm_num

theorem DE2_B : ∑ d ∈ DE2, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 731 / 120 := by
  unfold DE2
  norm_num

theorem DE2_sigma_gt_one : 1 < ∑ d ∈ DE2, (d - 1 : ℚ)⁻¹ := by
  rw [DE2_sigma]
  norm_num

theorem DE2_pow : ∀ d ∈ DE2, 252 ≤ d ^ 6 := by decide

theorem trunc_DE2 (M : ℕ) (hM₁ : 6 ≤ M) (hM : M ≤ 252) :
    labelsBelow DE2 1 M = (DE2 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_trunc DE2_ge (fun d hd ↦ le_trans hM (DE2_pow d hd)) (by omega)

theorem labelsBelow_DE2_16 : labelsBelow DE2 1 16 = LE2.toFinset :=
  (trunc_DE2 16 (by decide) (by decide)).trans (by decide)

theorem seed_DE2_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ LE2.toFinset, labelWeight q - 9),
    ∃ u ∈ LE2.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem E_DE2 : 9 ≤ ∑ q ∈ LE2.toFinset, labelWeight q := by decide

theorem gap_DE2 : 16 + 2 * 9 ≤ (∑ q ∈ LE2.toFinset, labelWeight q) + 2 := by decide

theorem W0_DE2 :
    (∑ d ∈ DE2, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (252 : ℚ) * ((∑ d ∈ DE2, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [DE2_B, DE2_sigma]
  norm_num

theorem weights_DE2 : ∀ q ∈ labelsBelow DE2 1 252, 16 ≤ labelWeight q → labelWeight q < 252 →
    labelWeight q ∈ ptsDE2 := by
  rw [trunc_DE2 252 (by decide) le_rfl]
  decide

theorem hcap_DE2 : ∀ w ∈ ptsDE2,
    w + 2 * 9 ≤ (∑ q ∈ labelsBelow DE2 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [ptsDE2, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact margin_at (S := 45) (trunc_DE2 16 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 45) (trunc_DE2 27 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 72) (trunc_DE2 36 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 108) (trunc_DE2 49 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 157) (trunc_DE2 81 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 319) (trunc_DE2 121 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 440) (trunc_DE2 216 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 656) (trunc_DE2 243 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 899) (trunc_DE2 251 (by decide) (by decide)) (by decide) (by decide)

theorem hfin_DE2 : ∀ w : ℕ, 16 ≤ w → w < 252 →
    (w = 16 ∨ w + 1 = 252 ∨ ∃ q ∈ labelsBelow DE2 1 252, labelWeight q = w) →
    w + 2 * 9 ≤ (∑ q ∈ labelsBelow DE2 1 w, labelWeight q) + 1 :=
  hfin_of_points ptsDE2 (by decide) (by decide) hcap_DE2 weights_DE2

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 7, 9, 11}`.** -/
theorem erdos124_of_contains_367911 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 7, 9, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  class_of_data (fun d hd ↦ by have := hD d hd; omega) DE2_ge hsub DE2_nonempty
    labelsBelow_DE2_16 seed_DE2_wit E_DE2 gap_DE2 DE2_sigma_gt_one (by decide) W0_DE2 hfin_DE2

/-! ## Class 3: every tuple containing `{4, 5, 7, 8, 9}` -/

/-- The seed tuple. -/
def DE3 : Finset ℕ := {4, 5, 7, 8, 9}

/-- The labels of `DE3` below the cap `25`. -/
def LE3 : List (ℕ × ℕ) := [(4, 1), (4, 2), (5, 1), (7, 1), (8, 1), (9, 1)]

/-- The check points on `[25, 1513)`. -/
def ptsDE3 : List ℕ := [25, 49, 64, 81, 125, 256, 343, 512, 625, 729, 1024, 1512]

theorem DE3_ge : ∀ d ∈ DE3, 2 ≤ d := by decide

theorem DE3_nonempty : DE3.Nonempty := by decide

theorem DE3_sigma : ∑ d ∈ DE3, (d - 1 : ℚ)⁻¹ = 57 / 56 := by
  unfold DE3
  norm_num

theorem DE3_B : ∑ d ∈ DE3, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 337 / 56 := by
  unfold DE3
  norm_num

theorem DE3_sigma_gt_one : 1 < ∑ d ∈ DE3, (d - 1 : ℚ)⁻¹ := by
  rw [DE3_sigma]
  norm_num

theorem DE3_pow : ∀ d ∈ DE3, 1513 ≤ d ^ 6 := by decide

theorem trunc_DE3 (M : ℕ) (hM₁ : 6 ≤ M) (hM : M ≤ 1513) :
    labelsBelow DE3 1 M = (DE3 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_trunc DE3_ge (fun d hd ↦ le_trans hM (DE3_pow d hd)) (by omega)

theorem labelsBelow_DE3_25 : labelsBelow DE3 1 25 = LE3.toFinset :=
  (trunc_DE3 25 (by decide) (by decide)).trans (by decide)

theorem seed_DE3_wit : ∀ n ∈ Finset.Icc 11 (∑ q ∈ LE3.toFinset, labelWeight q - 11),
    ∃ u ∈ LE3.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem E_DE3 : 11 ≤ ∑ q ∈ LE3.toFinset, labelWeight q := by decide

theorem gap_DE3 : 25 + 2 * 11 ≤ (∑ q ∈ LE3.toFinset, labelWeight q) + 2 := by decide

theorem W0_DE3 :
    (∑ d ∈ DE3, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (11 : ℚ) - 1 ≤
      (1513 : ℚ) * ((∑ d ∈ DE3, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [DE3_B, DE3_sigma]
  norm_num

theorem weights_DE3 : ∀ q ∈ labelsBelow DE3 1 1513, 25 ≤ labelWeight q → labelWeight q < 1513 →
    labelWeight q ∈ ptsDE3 := by
  rw [trunc_DE3 1513 (by decide) le_rfl]
  decide

theorem hcap_DE3 : ∀ w ∈ ptsDE3,
    w + 2 * 11 ≤ (∑ q ∈ labelsBelow DE3 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [ptsDE3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact margin_at (S := 49) (trunc_DE3 25 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 74) (trunc_DE3 49 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 123) (trunc_DE3 64 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 251) (trunc_DE3 81 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 332) (trunc_DE3 125 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 457) (trunc_DE3 256 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 713) (trunc_DE3 343 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 1056) (trunc_DE3 512 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 1568) (trunc_DE3 625 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 2193) (trunc_DE3 729 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 2922) (trunc_DE3 1024 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 3946) (trunc_DE3 1512 (by decide) (by decide)) (by decide) (by decide)

theorem hfin_DE3 : ∀ w : ℕ, 25 ≤ w → w < 1513 →
    (w = 25 ∨ w + 1 = 1513 ∨ ∃ q ∈ labelsBelow DE3 1 1513, labelWeight q = w) →
    w + 2 * 11 ≤ (∑ q ∈ labelsBelow DE3 1 w, labelWeight q) + 1 :=
  hfin_of_points ptsDE3 (by decide) (by decide) hcap_DE3 weights_DE3

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 7, 8, 9}`.** -/
theorem erdos124_of_contains_45789 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 7, 8, 9} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  class_of_data (fun d hd ↦ by have := hD d hd; omega) DE3_ge hsub DE3_nonempty
    labelsBelow_DE3_25 seed_DE3_wit E_DE3 gap_DE3 DE3_sigma_gt_one (by decide) W0_DE3 hfin_DE3

/-! ## Class 4: every tuple containing `{3, 6, 7, 10, 11}` -/

/-- The seed tuple. -/
def DE4 : Finset ℕ := {3, 6, 7, 10, 11}

/-- The labels of `DE4` below the cap `16`. -/
def LE4 : List (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (7, 1), (10, 1), (11, 1)]

/-- The check points on `[16, 297)`. -/
def ptsDE4 : List ℕ := [16, 27, 36, 49, 81, 100, 121, 216, 243, 296]

theorem DE4_ge : ∀ d ∈ DE4, 2 ≤ d := by decide

theorem DE4_nonempty : DE4.Nonempty := by decide

theorem DE4_sigma : ∑ d ∈ DE4, (d - 1 : ℚ)⁻¹ = 97 / 90 := by
  unfold DE4
  norm_num

theorem DE4_B : ∑ d ∈ DE4, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 547 / 90 := by
  unfold DE4
  norm_num

theorem DE4_sigma_gt_one : 1 < ∑ d ∈ DE4, (d - 1 : ℚ)⁻¹ := by
  rw [DE4_sigma]
  norm_num

theorem DE4_pow : ∀ d ∈ DE4, 297 ≤ d ^ 6 := by decide

theorem trunc_DE4 (M : ℕ) (hM₁ : 6 ≤ M) (hM : M ≤ 297) :
    labelsBelow DE4 1 M = (DE4 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_trunc DE4_ge (fun d hd ↦ le_trans hM (DE4_pow d hd)) (by omega)

theorem labelsBelow_DE4_16 : labelsBelow DE4 1 16 = LE4.toFinset :=
  (trunc_DE4 16 (by decide) (by decide)).trans (by decide)

theorem seed_DE4_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ LE4.toFinset, labelWeight q - 9),
    ∃ u ∈ LE4.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem E_DE4 : 9 ≤ ∑ q ∈ LE4.toFinset, labelWeight q := by decide

theorem gap_DE4 : 16 + 2 * 9 ≤ (∑ q ∈ LE4.toFinset, labelWeight q) + 2 := by decide

theorem W0_DE4 :
    (∑ d ∈ DE4, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (297 : ℚ) * ((∑ d ∈ DE4, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [DE4_B, DE4_sigma]
  norm_num

theorem weights_DE4 : ∀ q ∈ labelsBelow DE4 1 297, 16 ≤ labelWeight q → labelWeight q < 297 →
    labelWeight q ∈ ptsDE4 := by
  rw [trunc_DE4 297 (by decide) le_rfl]
  decide

theorem hcap_DE4 : ∀ w ∈ ptsDE4,
    w + 2 * 9 ≤ (∑ q ∈ labelsBelow DE4 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [ptsDE4, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact margin_at (S := 46) (trunc_DE4 16 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 46) (trunc_DE4 27 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 73) (trunc_DE4 36 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 109) (trunc_DE4 49 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 158) (trunc_DE4 81 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 239) (trunc_DE4 100 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 339) (trunc_DE4 121 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 460) (trunc_DE4 216 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 676) (trunc_DE4 243 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 919) (trunc_DE4 296 (by decide) (by decide)) (by decide) (by decide)

theorem hfin_DE4 : ∀ w : ℕ, 16 ≤ w → w < 297 →
    (w = 16 ∨ w + 1 = 297 ∨ ∃ q ∈ labelsBelow DE4 1 297, labelWeight q = w) →
    w + 2 * 9 ≤ (∑ q ∈ labelsBelow DE4 1 w, labelWeight q) + 1 :=
  hfin_of_points ptsDE4 (by decide) (by decide) hcap_DE4 weights_DE4

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 7, 10, 11}`.** -/
theorem erdos124_of_contains_3671011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 7, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  class_of_data (fun d hd ↦ by have := hD d hd; omega) DE4_ge hsub DE4_nonempty
    labelsBelow_DE4_16 seed_DE4_wit E_DE4 gap_DE4 DE4_sigma_gt_one (by decide) W0_DE4 hfin_DE4

/-! ## Class 5: every tuple containing `{3, 6, 8, 9, 10}` -/

/-- The seed tuple. -/
def DE5 : Finset ℕ := {3, 6, 8, 9, 10}

/-- The labels of `DE5` below the cap `16`.  The weight `9` occurs twice. -/
def LE5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (8, 1), (9, 1), (10, 1)]

/-- The check points on `[16, 267)`. -/
def ptsDE5 : List ℕ := [16, 27, 36, 64, 81, 100, 216, 243, 266]

theorem DE5_ge : ∀ d ∈ DE5, 2 ≤ d := by decide

theorem DE5_nonempty : DE5.Nonempty := by decide

theorem DE5_sigma : ∑ d ∈ DE5, (d - 1 : ℚ)⁻¹ = 2719 / 2520 := by
  unfold DE5
  norm_num

theorem DE5_B : ∑ d ∈ DE5, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 15319 / 2520 := by
  unfold DE5
  norm_num

theorem DE5_sigma_gt_one : 1 < ∑ d ∈ DE5, (d - 1 : ℚ)⁻¹ := by
  rw [DE5_sigma]
  norm_num

theorem DE5_pow : ∀ d ∈ DE5, 267 ≤ d ^ 6 := by decide

theorem trunc_DE5 (M : ℕ) (hM₁ : 6 ≤ M) (hM : M ≤ 267) :
    labelsBelow DE5 1 M = (DE5 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_trunc DE5_ge (fun d hd ↦ le_trans hM (DE5_pow d hd)) (by omega)

theorem labelsBelow_DE5_16 : labelsBelow DE5 1 16 = LE5.toFinset :=
  (trunc_DE5 16 (by decide) (by decide)).trans (by decide)

theorem seed_DE5_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ LE5.toFinset, labelWeight q - 8),
    ∃ u ∈ LE5.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem E_DE5 : 8 ≤ ∑ q ∈ LE5.toFinset, labelWeight q := by decide

theorem gap_DE5 : 16 + 2 * 8 ≤ (∑ q ∈ LE5.toFinset, labelWeight q) + 2 := by decide

theorem W0_DE5 :
    (∑ d ∈ DE5, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (267 : ℚ) * ((∑ d ∈ DE5, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [DE5_B, DE5_sigma]
  norm_num

theorem weights_DE5 : ∀ q ∈ labelsBelow DE5 1 267, 16 ≤ labelWeight q → labelWeight q < 267 →
    labelWeight q ∈ ptsDE5 := by
  rw [trunc_DE5 267 (by decide) le_rfl]
  decide

theorem hcap_DE5 : ∀ w ∈ ptsDE5,
    w + 2 * 8 ≤ (∑ q ∈ labelsBelow DE5 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [ptsDE5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact margin_at (S := 45) (trunc_DE5 16 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 45) (trunc_DE5 27 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 72) (trunc_DE5 36 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 108) (trunc_DE5 64 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 172) (trunc_DE5 81 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 334) (trunc_DE5 100 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 434) (trunc_DE5 216 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 650) (trunc_DE5 243 (by decide) (by decide)) (by decide) (by decide)
  · exact margin_at (S := 893) (trunc_DE5 266 (by decide) (by decide)) (by decide) (by decide)

theorem hfin_DE5 : ∀ w : ℕ, 16 ≤ w → w < 267 →
    (w = 16 ∨ w + 1 = 267 ∨ ∃ q ∈ labelsBelow DE5 1 267, labelWeight q = w) →
    w + 2 * 8 ≤ (∑ q ∈ labelsBelow DE5 1 w, labelWeight q) + 1 :=
  hfin_of_points ptsDE5 (by decide) (by decide) hcap_DE5 weights_DE5

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 8, 9, 10}`.** -/
theorem erdos124_of_contains_368910 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 8, 9, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  class_of_data (fun d hd ↦ by have := hD d hd; omega) DE5_ge hsub DE5_nonempty
    labelsBelow_DE5_16 seed_DE5_wit E_DE5 gap_DE5 DE5_sigma_gt_one (by decide) W0_DE5 hfin_DE5

end Erdos124.Paper.ClassE
