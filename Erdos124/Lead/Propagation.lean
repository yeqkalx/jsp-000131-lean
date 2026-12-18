import Erdos124.Lead.Basic

/-!
# Interval propagation over powers

This file formalises the deterministic ending of the paper
(Section 27, "Integer coverage"): once the analytic part has produced one
interval of subset sums with a uniform margin at both edges, every larger
integer is a subset sum of the retained powers.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-! ## Elementary facts about the weight cutoff -/

lemma exponent_lt_of_pow_eq {d i W : ℕ} (hd : 2 ≤ d) (hW : 2 ≤ W) (h : d ^ i = W) : i < W := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp at h
    omega
  · calc i < 2 ^ i := Nat.lt_two_pow_self
      _ ≤ d ^ i := Nat.pow_le_pow_left hd i
      _ = W := h

lemma exponent_lt_of_pow_lt {d i W : ℕ} (hd : 2 ≤ d) (h : d ^ i < W) : i < W := by
  calc i < 2 ^ i := Nat.lt_two_pow_self
    _ ≤ d ^ i := Nat.pow_le_pow_left hd i
    _ < W := h

lemma labelsBelow_succ {D : Finset ℕ} {k W : ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hW : 2 ≤ W) :
    labelsBelow D k (W + 1) = labelsBelow D k W ∪ newLabels D k W := by
  ext p
  simp only [labelsBelow, newLabels, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, hi⟩, hk, hlt⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
    · have hiW : p.2 < W := exponent_lt_of_pow_lt (by have := hD p.1 hd; omega) h
      exact Or.inl ⟨⟨hd, hiW⟩, hk, h⟩
    · exact Or.inr ⟨⟨hd, hi⟩, hk, h⟩
  · rintro (⟨⟨hd, hi⟩, hk, hlt⟩ | ⟨⟨hd, hi⟩, hk, heq⟩)
    · exact ⟨⟨hd, hi.trans (Nat.lt_succ_self W)⟩, hk, Nat.lt_succ_of_lt hlt⟩
    · have hiW : p.2 < W := exponent_lt_of_pow_eq (by have := hD p.1 hd; omega) hW heq
      exact ⟨⟨hd, by omega⟩, hk, by omega⟩

lemma disjoint_labelsBelow_newLabels {D : Finset ℕ} {k W : ℕ} :
    Disjoint (labelsBelow D k W) (newLabels D k W) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [labelsBelow, newLabels, Finset.mem_filter] at hp hq
  omega

lemma capacity_succ {D : Finset ℕ} {k W : ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hW : 2 ≤ W) :
    capacity D k (W + 1) = capacity D k W + ∑ p ∈ newLabels D k W, p.1 ^ p.2 := by
  unfold capacity
  rw [labelsBelow_succ hD hW, Finset.sum_union disjoint_labelsBelow_newLabels]

lemma sum_newLabels {D : Finset ℕ} {k W : ℕ} :
    ∑ p ∈ newLabels D k W, p.1 ^ p.2 = (newLabels D k W).card * W := by
  calc ∑ p ∈ newLabels D k W, p.1 ^ p.2
      = ∑ _p ∈ newLabels D k W, W := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (Finset.mem_filter.mp hp).2.2
    _ = (newLabels D k W).card * W := by simp [Finset.sum_const, Nat.mul_comm]

/-! ## The single-label interval insertion -/

lemma labelSubsetSums_mono {T U : Finset (ℕ × ℕ)} (h : T ⊆ U) :
    labelSubsetSums T ⊆ labelSubsetSums U := by
  rintro n ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans h, rfl⟩

/-- Adding one label `p` to a good finite set `T` extends the covered interval,
provided the old total weight exceeds the new label's weight by `2 * E`. -/
lemma isGood_insert {E : ℕ} {T : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∉ T) (hgood : IsGood E T)
    (hmargin : p.1 ^ p.2 + 2 * E ≤ (∑ x ∈ T, x.1 ^ x.2) + 1) :
    IsGood E (insert p T) := by
  intro n hn hnle
  have hsum : (∑ x ∈ insert p T, x.1 ^ x.2) = (∑ x ∈ T, x.1 ^ x.2) + p.1 ^ p.2 := by
    rw [Finset.sum_insert hp, add_comm]
  rw [hsum] at hnle
  by_cases hcase : n + E ≤ ∑ x ∈ T, x.1 ^ x.2
  · exact labelSubsetSums_mono (Finset.subset_insert p T) (hgood n hn hcase)
  · have hcase' : (∑ x ∈ T, x.1 ^ x.2) < n + E := Nat.lt_of_not_ge hcase
    have hwle : p.1 ^ p.2 ≤ n := by omega
    have hn' : E ≤ n - p.1 ^ p.2 := by omega
    have hnle' : (n - p.1 ^ p.2) + E ≤ ∑ x ∈ T, x.1 ^ x.2 := by omega
    obtain ⟨s, hsT, hsums⟩ := hgood (n - p.1 ^ p.2) hn' hnle'
    have hps : p ∉ s := fun h => hp (hsT h)
    refine ⟨insert p s, ?_, ?_⟩
    · exact Finset.insert_subset_insert p hsT
    · rw [Finset.sum_insert hps, hsums]
      omega

end Erdos124.Lead
