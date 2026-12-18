import Erdos124.Lead.Core

/-!
# The zero-cutoff case (Erdős 124, first question)

This file proves the already-solved `k = 0` statement from `paper/Scope.md`
(after Alexeev): if `D` is a finite set of integers at least three with
`∑ d ∈ D, 1 / (d - 1) ≥ 1`, then every sufficiently large integer is in
`∑ d ∈ D, sumsOfDistinctPowers d 0`.

The proof is the elementary greedy interval argument: at every next label of
weight `w`, the total weight of all strictly smaller labels is at least
`(w - 1) * σ ≥ w - 1`, so the covered interval `[0, S]` extends to
`[0, S + w]`.  This is a complete, unconditional theorem (no sorry, no
axioms beyond the standard three).
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-! ## The least power above a cutoff -/

lemma pow_ge_exists {d W : ℕ} (hd : 2 ≤ d) : ∃ j, W ≤ d ^ j := by
  refine ⟨W, ?_⟩
  calc W ≤ 2 ^ W := le_of_lt Nat.lt_two_pow_self
    _ ≤ d ^ W := Nat.pow_le_pow_left hd W

/-- The least exponent `j` with `W ≤ d ^ j` (for `d ≥ 2`). -/
noncomputable def leastPowExp (d W : ℕ) : ℕ :=
  if h : 2 ≤ d then Nat.find (p := fun j => W ≤ d ^ j) (pow_ge_exists (W := W) h) else 0

lemma leastPowExp_spec {d W : ℕ} (hd : 2 ≤ d) :
    W ≤ d ^ leastPowExp d W := by
  simp only [leastPowExp, dif_pos hd]
  exact Nat.find_spec (p := fun j => W ≤ d ^ j) (pow_ge_exists (W := W) hd)

lemma leastPowExp_min {d W : ℕ} (hd : 2 ≤ d) {i : ℕ} (hi : i < leastPowExp d W) :
    d ^ i < W := by
  have h := Nat.find_min (p := fun j => W ≤ d ^ j) (pow_ge_exists (W := W) hd) (m := i) ?_
  · exact not_le.mp h
  · simpa only [leastPowExp, dif_pos hd] using hi

lemma leastPowExp_le {d W : ℕ} (hd : 2 ≤ d) : leastPowExp d W ≤ W := by
  have h : W ≤ d ^ W := by
    calc W ≤ 2 ^ W := le_of_lt Nat.lt_two_pow_self
      _ ≤ d ^ W := Nat.pow_le_pow_left hd W
  have hle := Nat.find_le (n := W) (p := fun j => W ≤ d ^ j)
    (h := pow_ge_exists (W := W) hd) h
  simpa only [leastPowExp, dif_pos hd] using hle

/-! ## Capacity below `W` is at least `W - 1` -/

/-- Exact decomposition of `capacity D 0 W` by rows. -/
lemma capacity_zero_eq_sum {D : Finset ℕ} {W : ℕ} (hD3 : ∀ d ∈ D, 3 ≤ d) :
    capacity D 0 W
      = ∑ d ∈ D, ∑ i ∈ Finset.range (leastPowExp d W), d ^ i := by
  classical
  let S := labelsBelow D 0 W
  have hpart : capacity D 0 W
      = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => p.1 = d), p.1 ^ p.2 := by
    unfold capacity
    symm
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p.1 ∈ D := by
      simp only [S, labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact hp.1.1
    rw [Finset.sum_ite_eq]
    simp [hpd]
  have hfib : ∀ d ∈ D, S.filter (fun p => p.1 = d)
      = (Finset.range (leastPowExp d W)).image (fun i => (d, i)) := by
    intro d hd
    have hd2 : 2 ≤ d := by have := hD3 d hd; omega
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpd⟩
      simp only [S, labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpS
      have hwlt : p.1 ^ p.2 < W := hpS.2.2
      have hpd' : p.1 = d := hpd
      have hle : p.2 < leastPowExp d W := by
        by_contra hnot
        have hle' : leastPowExp d W ≤ p.2 := Nat.le_of_not_lt hnot
        have hspec := leastPowExp_spec (d := d) (W := W) hd2
        have hmono : d ^ leastPowExp d W ≤ d ^ p.2 :=
          Nat.pow_le_pow_right (by omega) hle'
        rw [← hpd'] at hspec
        have := hwlt
        rw [← hpd'] at hmono
        omega
      refine Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hle, ?_⟩
      exact Prod.ext hpd.symm rfl
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hi' : i < leastPowExp d W := Finset.mem_range.mp hi
      have hilt : d ^ i < W := leastPowExp_min hd2 hi'
      have hiW : i < W := by
        have := leastPowExp_le (d := d) (W := W) hd2
        omega
      simp only [S, labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hd, hiW⟩, i.zero_le, hilt⟩, trivial⟩
  calc capacity D 0 W
      = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => p.1 = d), p.1 ^ p.2 := hpart
    _ = ∑ d ∈ D, ∑ i ∈ Finset.range (leastPowExp d W), d ^ i := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hfib d hd]
        have hinj : Set.InjOn (fun i => (d, i))
            ((Finset.range (leastPowExp d W) : Finset ℕ) : Set ℕ) := by
          intro i _ j _ hij
          exact (Prod.mk.inj hij).2
        rw [Finset.sum_image hinj]

/-- The geometric sum lower bound. -/
lemma geom_sum_ge {d W j : ℕ} (hd : 2 ≤ d) (hdj : W ≤ d ^ j) :
    ((W : ℚ) - 1) * ((d : ℚ) - 1)⁻¹ ≤ ∑ i ∈ Finset.range j, (d : ℚ) ^ i := by
  have hdq : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℚ) ≠ 1 := by linarith
  rw [geom_sum_eq hd1 j]
  have hinv : 0 ≤ ((d : ℚ) - 1)⁻¹ := by
    apply inv_nonneg.mpr
    linarith
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ hinv
  have hdjq : (W : ℚ) ≤ (d : ℚ) ^ j := by exact_mod_cast hdj
  linarith

/-- The greedy margin: the retained labels below `W` have total weight at least
`W - 1`. -/
lemma capacity_zero_lower {D : Finset ℕ} {W : ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hW : 1 ≤ W) :
    W - 1 ≤ capacity D 0 W := by
  have hcap := capacity_zero_eq_sum (D := D) (W := W) hD3
  have hcast : (capacity D 0 W : ℚ)
      = ∑ d ∈ D, ∑ i ∈ Finset.range (leastPowExp d W), (d : ℚ) ^ i := by
    rw [hcap]
    push_cast
    rfl
  have hspec : ∀ d ∈ D, W ≤ d ^ leastPowExp d W := by
    intro d hd
    have hd2 : 2 ≤ d := by have := hD3 d hd; omega
    exact leastPowExp_spec hd2
  have hlower : ((W : ℚ) - 1) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹
      ≤ ∑ d ∈ D, ∑ i ∈ Finset.range (leastPowExp d W), (d : ℚ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd2 : 2 ≤ d := by have := hD3 d hd; omega
    exact geom_sum_ge hd2 (hspec d hd)
  have hWq : (1 : ℚ) ≤ W := by exact_mod_cast hW
  have hnonneg : (0 : ℚ) ≤ (W : ℚ) - 1 := by linarith
  have hleft : (W : ℚ) - 1 ≤ ((W : ℚ) - 1) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
    nlinarith [hσ, hnonneg]
  have hfinQ : ((W - 1 : ℕ) : ℚ) ≤ (capacity D 0 W : ℚ) := by
    have hWsub : ((W - 1 : ℕ) : ℚ) = (W : ℚ) - 1 := by
      rw [Nat.cast_sub hW]
      norm_num
    rw [hWsub]
    rw [hcast]
    exact le_trans hleft hlower
  exact_mod_cast hfinQ

/-! ## The base interval -/

/-- `|D|` labels of weight `1` represent every integer in `[0, |D|]`. -/
lemma isGood_zero_image (G : Finset ℕ) :
    IsGood 0 (G.image (fun d => (d, 0))) := by
  induction G using Finset.induction_on with
  | empty =>
      intro n _ hnle
      have hn0 : n = 0 := by simpa using hnle
      subst hn0
      exact ⟨∅, Finset.empty_subset _, by simp⟩
  | insert d G hd ih =>
      have hset : (insert d G).image (fun d => (d, 0))
          = insert (d, 0) (G.image (fun d => (d, 0))) := by
        simp
      rw [hset]
      have hpnot : (d, 0) ∉ G.image (fun d => (d, 0)) := by
        intro h
        rcases Finset.mem_image.mp h with ⟨e, heG, heq⟩
        have hed : e = d := by
          have := congrArg Prod.fst heq
          simpa using this
        exact hd (hed ▸ heG)
      have hmargin : (d, 0).1 ^ (d, 0).2 + 2 * 0
          ≤ (∑ x ∈ G.image (fun d => (d, 0)), x.1 ^ x.2) + 1 := by
        simp
      exact isGood_insert hpnot ih hmargin

lemma labelsBelow_zero_two {D : Finset ℕ} (hD3 : ∀ d ∈ D, 3 ≤ d) :
    labelsBelow D 0 2 = D.image (fun d => (d, 0)) := by
  ext p
  constructor
  · intro hp
    simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hd, hp2lt⟩, _, hpw⟩ := hp
    have hp2 : p.2 = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp2lt with h | h
      · omega
      · exfalso
        rw [h] at hpw
        simp at hpw
        have := hD3 p.1 hd
        omega
    refine Finset.mem_image.mpr ⟨p.1, hd, ?_⟩
    exact Prod.ext rfl hp2.symm
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    simp [labelsBelow, hd]

lemma isGood_zero_two {D : Finset ℕ} (hD3 : ∀ d ∈ D, 3 ≤ d) :
    IsGood 0 (labelsBelow D 0 2) := by
  rw [labelsBelow_zero_two hD3]
  exact isGood_zero_image D

/-! ## The zero-cutoff theorem -/

theorem analyticCore_zero {D : Finset ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    AnalyticCore D 0 := by
  refine ⟨2, 0, le_rfl, isGood_zero_two hD3, ?_⟩
  intro W hW _
  have hW1 : 1 ≤ W := le_trans (by omega) hW
  have hcap := capacity_zero_lower (D := D) (W := W) hD3 hσ hW1
  omega

/-- **Erdős 124, zero cutoff** (the solved first question): all sufficiently large
integers are sums of distinct powers `d ^ i`, `i ≥ 0`, `d ∈ D`. -/
theorem erdos124_zero {D : Finset ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 := by
  have hne : D.Nonempty := by
    by_contra h
    have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hσ
    norm_num at hσ
  exact eventually_of_analyticCore hD3 hne (analyticCore_zero hD3 hσ)

/-- **Erdős 124, zero cutoff, every integer**: the greedy interval argument in fact
represents every natural number, not merely all sufficiently large ones. -/
theorem erdos124_zero_all {D : Finset ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    ∀ n : ℕ, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 := by
  have hne : D.Nonempty := by
    by_contra h
    have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hσ
    norm_num at hσ
  have hmargin : ∀ W, 2 ≤ W →
      (∃ p : ℕ × ℕ, p.1 ∈ D ∧ 0 ≤ p.2 ∧ p.1 ^ p.2 = W) →
      W + 2 * 0 ≤ capacity D 0 W + 1 := by
    intro W hW _
    have hW1 : 1 ≤ W := le_trans (by omega) hW
    have hcap := capacity_zero_lower (D := D) (W := W) hD3 hσ hW1
    omega
  have h := mem_sumset_of_prefix (D := D) (k := 0) (Y := 2) (E := 0)
    hD3 hne le_rfl (isGood_zero_two hD3) hmargin
  intro n
  exact h n (Nat.zero_le n)

end Erdos124.Lead
