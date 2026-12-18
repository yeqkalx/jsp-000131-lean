import Mathlib

open Filter
open scoped Pointwise

namespace Erdos124

/-- The set of integers which are the sum of distinct powers `d ^ i` with `i ≥ k`. -/
def sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {x | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = x}

theorem zero_mem_sumsOfDistinctPowers (d k : ℕ) : 0 ∈ sumsOfDistinctPowers d k :=
  ⟨∅, by simp, by simp⟩

theorem mem_sumsOfDistinctPowers_of_sum {d k : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, k ≤ i) :
    ∑ i ∈ s, d ^ i ∈ sumsOfDistinctPowers d k := ⟨s, hs, rfl⟩

theorem pow_mem_sumsOfDistinctPowers {d k j : ℕ} (h : k ≤ j) :
    d ^ j ∈ sumsOfDistinctPowers d k :=
  mem_sumsOfDistinctPowers_of_sum {j} (by simp [h])

/-- Moving the cutoff down enlarges the set. -/
theorem sumsOfDistinctPowers_anti (d : ℕ) {k k' : ℕ} (h : k' ≤ k) :
    sumsOfDistinctPowers d k ⊆ sumsOfDistinctPowers d k' :=
  fun _ ⟨s, hs, hsum⟩ ↦ ⟨s, fun i hi ↦ le_trans h (hs i hi), hsum⟩

/-- Scaling by a power of the base shifts the cutoff up. -/
theorem mul_pow_mem_sumsOfDistinctPowers {d k x m : ℕ} (hx : x ∈ sumsOfDistinctPowers d k) :
    d ^ m * x ∈ sumsOfDistinctPowers d (k + m) := by
  rcases hx with ⟨s, hs, rfl⟩
  refine ⟨s.image (fun i ↦ i + m), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have := hs j hj
    omega
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, mul_comm]
    · intro a _ b _ h
      dsimp at h
      omega

theorem mem_sum_sumsOfDistinctPowers {D : Finset ℕ} {k n : ℕ} :
    n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k ↔
      ∃ f : ℕ → ℕ, (∀ d ∈ D, f d ∈ sumsOfDistinctPowers d k) ∧ ∑ d ∈ D, f d = n := by
  rw [Set.mem_finsetSum]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun d hd ↦ hg hd, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, fun {d} hd ↦ hf d hd, rfl⟩

/-! ### Labels -/

/-- The weight of the label `(d, j)` is `d ^ j`. -/
def labelWeight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2

/-- The labels `(d, j)` with `d ∈ D`, `k ≤ j` and `d ^ j < M`.  The bound `j < M + 1` is
harmless because `d ^ j < M` implies `j < M` as soon as `d ≥ 2`. -/
def labelsBelow (D : Finset ℕ) (k M : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range (M + 1)).filter (fun p ↦ k ≤ p.2 ∧ labelWeight p < M)

/-- The set of subset sums of a finset of labels. -/
def labelSums (s : Finset (ℕ × ℕ)) : Set ℕ :=
  {x | ∃ t ⊆ s, ∑ p ∈ t, labelWeight p = x}

theorem zero_mem_labelSums (s : Finset (ℕ × ℕ)) : 0 ∈ labelSums s :=
  ⟨∅, Finset.empty_subset _, by simp⟩

theorem mem_labelSums_of_sum {s : Finset (ℕ × ℕ)} {t : Finset (ℕ × ℕ)} (ht : t ⊆ s) :
    ∑ p ∈ t, labelWeight p ∈ labelSums s := ⟨t, ht, rfl⟩

theorem mem_labelsBelow {D : Finset ℕ} {k M : ℕ} {p : ℕ × ℕ} (hp : p ∈ labelsBelow D k M) :
    p.1 ∈ D ∧ k ≤ p.2 ∧ labelWeight p < M := by
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  exact ⟨hp.1.1, hp.2.1, hp.2.2⟩

theorem sum_labelsBelow (D : Finset ℕ) (k M : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ labelsBelow D k M, f p.1 p.2 =
      ∑ d ∈ D, ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < M), f d j := by
  unfold labelsBelow
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labelWeight, Prod.fst, Prod.snd]
  rfl

/-- The subset sums of the labels below `M` are sums of elements of `sumsOfDistinctPowers`. -/
theorem labelSums_labelsBelow_subset (D : Finset ℕ) (k M : ℕ) :
    labelSums (labelsBelow D k M) ⊆ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  rintro x ⟨t, ht, rfl⟩
  rw [Set.mem_finsetSum]
  refine ⟨fun d ↦ ∑ j ∈ (t.filter (fun p ↦ p.1 = d)).image Prod.snd, d ^ j, ?_, ?_⟩
  · intro d _
    refine mem_sumsOfDistinctPowers_of_sum _ ?_
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    have hp' := mem_labelsBelow (ht (Finset.mem_filter.mp hp).1)
    exact hp'.2.1
  · have hfib : ∑ p ∈ t, labelWeight p =
        ∑ d ∈ D, ∑ p ∈ t.filter (fun p ↦ p.1 = d), labelWeight p :=
      (Finset.sum_fiberwise_of_maps_to (s := t) (t := D) (g := Prod.fst)
        (fun p hp ↦ (mem_labelsBelow (ht hp)).1) labelWeight).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have himg : ∑ p ∈ t.filter (fun p ↦ p.1 = d), labelWeight p =
        ∑ j ∈ (t.filter (fun p ↦ p.1 = d)).image Prod.snd, d ^ j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have h1 := (Finset.mem_filter.mp hp).2
        simp only [labelWeight, h1]
      · intro p hp q hq hpq
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp hq).2
        ext
        · exact h1.trans h2.symm
        · exact hpq
    exact himg.symm

end Erdos124
