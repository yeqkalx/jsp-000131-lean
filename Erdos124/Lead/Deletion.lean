import Erdos124.Lead.Core
import Erdos124.Lead.ZeroCase

/-!
# Finite deletions and cutoffs

The paper's Theorem 1 is stated in the introduction in an equivalent form:
one may delete an arbitrary finite set of labels `(d, j)` from the infinite
family and still represent all sufficiently large integers.

This file formalizes that equivalence.  It is purely combinatorial.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-- A finite set of labels is admissible for cutoff `k` over `D`. -/
def AdmissibleLabels (D : Finset ℕ) (k : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, p.1 ∈ D ∧ k ≤ p.2

/-- Sums of finitely many labels with base in `D` and exponent at least `k`. -/
def cutoffSums (D : Finset ℕ) (k : ℕ) : Set ℕ :=
  { n | ∃ T : Finset (ℕ × ℕ), AdmissibleLabels D k T ∧ ∑ p ∈ T, p.1 ^ p.2 = n }

/-- Sums of finitely many labels with base in `D` and exponent at least `0`,
avoiding a fixed finite set `S` of deleted labels. -/
def deletedSums (D : Finset ℕ) (S : Finset (ℕ × ℕ)) : Set ℕ :=
  { n | ∃ T : Finset (ℕ × ℕ), AdmissibleLabels D 0 T ∧ (∀ p ∈ T, p ∉ S) ∧
        ∑ p ∈ T, p.1 ^ p.2 = n }

/-! ## Cutoff sums versus the official sumset -/

lemma cutoffSums_subset_official {D : Finset ℕ} {k : ℕ} :
    cutoffSums D k ⊆ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  rintro n ⟨T, hT, hsum⟩
  let W := 1 + (∑ p ∈ T, p.1 ^ p.2) + (∑ p ∈ T, p.2)
  have hTsub : T ⊆ labelsBelow D k W := by
    intro p hp
    have hTp := hT p hp
    have hsumw : p.1 ^ p.2 ≤ ∑ q ∈ T, q.1 ^ q.2 :=
      Finset.single_le_sum (f := fun q : ℕ × ℕ => q.1 ^ q.2)
        (fun q _ => Nat.zero_le _) hp
    have hsume : p.2 ≤ ∑ q ∈ T, q.2 :=
      Finset.single_le_sum (f := fun q : ℕ × ℕ => q.2)
        (fun q _ => Nat.zero_le _) hp
    simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hTp.1, by omega⟩, hTp.2, by omega⟩
  have hmem : (∑ p ∈ T, p.1 ^ p.2) ∈ labelSubsetSums (labelsBelow D k W) :=
    labelSubsetSums_mono hTsub ⟨T, subset_refl _, rfl⟩
  rw [← hsum]
  exact labelSubsetSums_subset_sumset (D := D) (k := k) (W := W) (subset_refl _) hmem

lemma mem_cutoffSums_of_mem_sumset {D : Finset ℕ} {k n : ℕ}
    (hn : n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) :
    n ∈ cutoffSums D k := by
  rw [Set.mem_finsetSum] at hn
  rcases hn with ⟨f, hf, rfl⟩
  classical
  let s : ℕ → Finset ℕ := fun d =>
    if hd : d ∈ D then Classical.choose (hf hd) else ∅
  have hs : ∀ d ∈ D, (∀ i ∈ s d, k ≤ i) ∧ ∑ i ∈ s d, d ^ i = f d := by
    intro d hd
    have h := Classical.choose_spec (hf hd)
    have hsd : s d = Classical.choose (hf hd) := by simp [s, hd]
    rw [hsd]
    exact h
  let T : Finset (ℕ × ℕ) :=
    (D.sigma (fun d => s d)).image (fun x : Σ _ : ℕ, ℕ => (x.1, x.2))
  have hT : AdmissibleLabels D k T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_sigma.mp hx
    exact ⟨hx'.1, (hs x.1 hx'.1).1 x.2 hx'.2⟩
  have hTsum : ∑ p ∈ T, p.1 ^ p.2 = ∑ d ∈ D, f d := by
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => ((x.1, x.2) : ℕ × ℕ))
        ((D.sigma (fun d => s d) : Finset (Σ _ : ℕ, ℕ)) : Set (Σ _ : ℕ, ℕ)) := by
      intro x _ y _ hxy
      have h1 : x.1 = y.1 := congrArg Prod.fst hxy
      have h2 : x.2 = y.2 := congrArg Prod.snd hxy
      cases x with
      | mk a b =>
        cases y with
        | mk c e =>
          simp only at h1 h2
          subst h1
          subst h2
          rfl
    dsimp only [T]
    rw [Finset.sum_image hinj]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro d hd
    exact (hs d hd).2
  exact ⟨T, hT, hTsum⟩

lemma official_subset_cutoffSums {D : Finset ℕ} {k : ℕ} :
    (∑ d ∈ D, sumsOfDistinctPowers d k) ⊆ cutoffSums D k := by
  intro n hn
  exact mem_cutoffSums_of_mem_sumset hn

/-- The label description of finite sums agrees with the official sumset. -/
theorem cutoffSums_eq (D : Finset ℕ) (k : ℕ) :
    cutoffSums D k = ∑ d ∈ D, sumsOfDistinctPowers d k :=
  Set.Subset.antisymm cutoffSums_subset_official official_subset_cutoffSums

/-! ## Deleting finitely many labels -/

lemma deletedSums_cutoff {D : Finset ℕ} {k : ℕ} :
    deletedSums D (D ×ˢ Finset.range k) = cutoffSums D k := by
  ext n
  constructor
  · rintro ⟨T, hT, hdisj, hsum⟩
    refine ⟨T, ?_, hsum⟩
    intro p hp
    have hTp := hT p hp
    refine ⟨hTp.1, ?_⟩
    by_contra hnot
    have hp2 : p.2 < k := Nat.lt_of_not_ge hnot
    exact hdisj p hp (Finset.mem_product.mpr ⟨hTp.1, Finset.mem_range.mpr hp2⟩)
  · rintro ⟨T, hT, hsum⟩
    refine ⟨T, fun p hp => ⟨(hT p hp).1, Nat.zero_le _⟩, ?_, hsum⟩
    intro p hp hpS
    have hprod := Finset.mem_product.mp hpS
    have hp2 : p.2 < k := Finset.mem_range.mp hprod.2
    have hge := (hT p hp).2
    omega

lemma cutoffSums_subset_deletedSums {D : Finset ℕ} {S : Finset (ℕ × ℕ)} :
    cutoffSums D (1 + ∑ p ∈ S, p.2) ⊆ deletedSums D S := by
  rintro n ⟨T, hT, rfl⟩
  refine ⟨T, ?_, ?_, rfl⟩
  · intro p hp
    exact ⟨(hT p hp).1, Nat.zero_le _⟩
  · intro p hp hpS
    have hge := (hT p hp).2
    have hle : p.2 ≤ ∑ q ∈ S, q.2 :=
      Finset.single_le_sum (fun q _ => Nat.zero_le _) hpS
    omega

/-- The paper's equivalence: eventual coverage for all cutoffs is the same as
eventual coverage after deleting any finite set of labels. -/
theorem all_cutoffs_iff_all_deletions (D : Finset ℕ) :
    (∀ k, ∀ᶠ n in atTop, n ∈ cutoffSums D k) ↔
    (∀ S : Finset (ℕ × ℕ), ∀ᶠ n in atTop, n ∈ deletedSums D S) := by
  constructor
  · intro h S
    filter_upwards [h (1 + ∑ p ∈ S, p.2)] with n hn
    exact cutoffSums_subset_deletedSums hn
  · intro h k
    have hS := h (D ×ˢ Finset.range k)
    filter_upwards [hS] with n hn
    rwa [deletedSums_cutoff] at hn

/-- The same equivalence with the official `sumsOfDistinctPowers` sumset. -/
theorem all_cutoffs_official_iff_all_deletions (D : Finset ℕ) :
    (∀ k, ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) ↔
    (∀ S : Finset (ℕ × ℕ), ∀ᶠ n in atTop, n ∈ deletedSums D S) := by
  rw [← all_cutoffs_iff_all_deletions]
  simp [cutoffSums_eq]

/-- Conditional form of the paper's deletion statement: if the analytic core holds
for every positive cutoff, then deleting any finite set of labels still leaves a
cofinite set of subset sums. -/
theorem all_deletions_of_core {D : Finset ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hcore : ∀ k, k ≠ 0 → AnalyticCore D k) :
    ∀ S : Finset (ℕ × ℕ), ∀ᶠ n in atTop, n ∈ deletedSums D S := by
  have hne : D.Nonempty := by
    by_contra h
    have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hσ
    norm_num at hσ
  rw [← all_cutoffs_official_iff_all_deletions]
  intro k
  by_cases hk : k = 0
  · subst hk
    exact erdos124_zero hD3 hσ
  · exact eventually_of_analyticCore hD3 hne (hcore k hk)

end Erdos124.Lead
