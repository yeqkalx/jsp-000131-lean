import Erdos124.Defs

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# The zero cutoff

For `k = 0` every nonnegative integer is a sum of distinct powers, provided the reciprocal sum
`σ = ∑_{d ∈ D} 1/(d-1)` is at least one.  This is the classical Brown-type propagation argument:
process the labels `(d, j)` in increasing order of weight; the labels strictly below a weight `w`
have total weight at least `(w-1) σ ≥ w-1`, so an interval `[0, S]` of subset sums can always be
extended by the next label.
-/

/-- Brown's criterion for a finite family of labelled weights: if `1` occurs, and for every label
the total weight of the strictly smaller labels is at least its weight minus one, then the subset
sums cover the whole interval `[0, ∑ w]`. -/
theorem subsetSums_cover_of_gap {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι)
    (hw : ∀ p ∈ s, 1 ≤ w p) (hone : ∃ p ∈ s, w p = 1)
    (hgap : ∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + 1) :
    ∀ n ≤ ∑ q ∈ s, w q, ∃ t ⊆ s, ∑ q ∈ t, w q = n := by
  refine Finset.strongInductionOn
    (p := fun s ↦ (∀ p ∈ s, 1 ≤ w p) → (∃ p ∈ s, w p = 1) →
      (∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + 1) →
      ∀ n ≤ ∑ q ∈ s, w q, ∃ t ⊆ s, ∑ q ∈ t, w q = n) s ?_ hw hone hgap
  intro s ih hw hone hgap n hn
  rcases hone with ⟨q₀, hq₀, hq₀w⟩
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image s w ⟨q₀, hq₀⟩
  set t := s.erase p
  have htsub : t ⊂ s := Finset.erase_ssubset hp
  have hsum : ∑ q ∈ s, w q = ∑ q ∈ t, w q + w p := by
    rw [← Finset.add_sum_erase s w hp, add_comm]
  by_cases ht : t = ∅
  · have hq₀p : q₀ = p := by
      by_contra hne
      have : q₀ ∈ t := Finset.mem_erase.mpr ⟨hne, hq₀⟩
      simp [ht] at this
    have hwp : w p = 1 := by rw [← hq₀p]; exact hq₀w
    have hsum' : ∑ q ∈ s, w q = w p := by rw [hsum, ht]; simp
    have hn1 : n ≤ 1 := by omega
    interval_cases n
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp [hwp]⟩
  · have hwt : ∀ q ∈ t, 1 ≤ w q := fun q hq ↦ hw q (Finset.mem_of_mem_erase hq)
    have honet : ∃ q ∈ t, w q = 1 := by
      by_cases hwp : w p = 1
      · obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp ht
        refine ⟨q, hq, ?_⟩
        have h1 := hpmax q (Finset.mem_of_mem_erase hq)
        have h2 := hwt q hq
        omega
      · refine ⟨q₀, Finset.mem_erase.mpr ⟨?_, hq₀⟩, hq₀w⟩
        rintro rfl
        exact hwp hq₀w
    have hgapt : ∀ q ∈ t, w q ≤ (∑ r ∈ t.filter (fun r ↦ w r < w q), w r) + 1 := by
      intro q hq
      have hq' : q ∈ s := Finset.mem_of_mem_erase hq
      have hfilt : s.filter (fun r ↦ w r < w q) = t.filter (fun r ↦ w r < w q) := by
        ext r
        simp only [Finset.mem_filter, t, Finset.mem_erase]
        constructor
        · rintro ⟨hrs, hrq⟩
          refine ⟨⟨?_, hrs⟩, hrq⟩
          rintro rfl
          have := hpmax q hq'
          omega
        · rintro ⟨⟨_, hrs⟩, hrq⟩
          exact ⟨hrs, hrq⟩
      have h1 := hgap q hq'
      rw [hfilt] at h1
      exact h1
    have iht := ih t htsub hwt honet hgapt
    by_cases hn' : n ≤ ∑ q ∈ t, w q
    · obtain ⟨u, hut, hu⟩ := iht n hn'
      exact ⟨u, hut.trans (Finset.erase_subset p s), hu⟩
    · have hnp : w p ≤ n := by
        have h1 := hgap p hp
        have h2 : ∑ r ∈ s.filter (fun r ↦ w r < w p), w r ≤ ∑ q ∈ t, w q := by
          refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
          simp only [Finset.mem_filter] at hr
          refine Finset.mem_erase.mpr ⟨?_, hr.1⟩
          rintro rfl
          simp at hr
        omega
      have hn'' : n - w p ≤ ∑ q ∈ t, w q := by omega
      obtain ⟨u, hut, hu⟩ := iht (n - w p) hn''
      refine ⟨insert p u, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hp
        · exact Finset.mem_of_mem_erase (hut hr)
      · rw [Finset.sum_insert (fun h ↦ Finset.notMem_erase p s (hut h)), hu]
        omega

/-! ### Capacity of a single row -/

/-- The sum of all powers of `d` that are strictly below `w`. -/
def powSumBelow (d w : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (w + 1)).filter (fun j ↦ d ^ j < w), d ^ j

theorem mul_sum_range_pow (d J : ℕ) (hd : 1 ≤ d) :
    (d - 1) * ∑ j ∈ Finset.range J, d ^ j + 1 = d ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc (d - 1) * ∑ j ∈ Finset.range J, d ^ j + (d - 1) * d ^ J + 1
        = ((d - 1) * ∑ j ∈ Finset.range J, d ^ j + 1) + (d - 1) * d ^ J := by ring
      _ = d ^ J + (d - 1) * d ^ J := by rw [ih]
      _ = ((d - 1) + 1) * d ^ J := by ring
      _ = d ^ (J + 1) := by rw [Nat.sub_add_cancel hd, mul_comm, ← pow_succ]

/-- The powers of `d` below `w` have total weight at least `(w-1)/(d-1)`. -/
theorem mul_powSumBelow_ge {d w : ℕ} (hd : 2 ≤ d) (hw : 1 ≤ w) :
    w - 1 ≤ (d - 1) * powSumBelow d w := by
  rcases eq_or_lt_of_le hw with rfl | hw'
  · simp
  · set J := Nat.log d (w - 1)
    have hJw : J < w := by
      have h1 : J < d ^ J := Nat.lt_pow_self (by omega)
      have h2 : d ^ J ≤ w - 1 := Nat.pow_log_le_self d (by omega)
      omega
    have hsub : Finset.range (J + 1) ⊆ (Finset.range (w + 1)).filter (fun j ↦ d ^ j < w) := by
      intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      refine ⟨by omega, ?_⟩
      have hjJ : j ≤ J := Nat.le_of_lt_succ hj
      have h1 : d ^ j ≤ d ^ J := Nat.pow_le_pow_right (by omega) hjJ
      have h2 : d ^ J ≤ w - 1 := Nat.pow_log_le_self d (by omega)
      omega
    have hle : ∑ j ∈ Finset.range (J + 1), d ^ j ≤ powSumBelow d w :=
      Finset.sum_le_sum_of_subset hsub
    have hmul : (d - 1) * ∑ j ∈ Finset.range (J + 1), d ^ j ≤ (d - 1) * powSumBelow d w :=
      Nat.mul_le_mul_left _ hle
    have hid := mul_sum_range_pow d (J + 1) (by omega)
    have hlt : w - 1 < d ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) (w - 1)
    omega

/-! ### The gap condition for the labels -/

theorem sum_labelsBelow_filter (D : Finset ℕ) (k M : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (f : ℕ × ℕ → ℕ) :
    ∑ p ∈ (labelsBelow D k M).filter P, f p =
      ∑ d ∈ D, ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < M ∧ P (d, j)),
        f (d, j) := by
  unfold labelsBelow
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labelWeight, Prod.fst, Prod.snd]
  by_cases h1 : k ≤ j <;> by_cases h2 : d ^ j < M <;> by_cases h3 : P (d, j) <;>
    simp [h1, h2, h3]

theorem sum_labelsBelow_filter_lt_zero (D : Finset ℕ) (M w : ℕ) :
    ∑ p ∈ (labelsBelow D 0 M).filter (fun p ↦ labelWeight p < w), labelWeight p =
      ∑ d ∈ D, ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ d ^ j < M ∧ d ^ j < w), d ^ j := by
  unfold labelsBelow
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labelWeight, Prod.fst, Prod.snd]
  by_cases h1 : d ^ j < M <;> by_cases h2 : d ^ j < w <;> simp [h1, h2]

/-- The labels strictly below a label of weight `w` have total weight at least `w - 1`. -/
theorem labelsBelow_gap {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {M : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ labelsBelow D 0 M) :
    labelWeight p ≤
      (∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1 := by
  have hp' := mem_labelsBelow hp
  set w := labelWeight p
  have hwM : w < M := hp'.2.2
  have hw1 : 1 ≤ w := by
    have : 1 ≤ p.1 := by have := hD p.1 hp'.1; omega
    exact Nat.one_le_pow p.2 p.1 this
  have hsum : ∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < w), labelWeight q =
      ∑ d ∈ D, ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ d ^ j < M ∧ d ^ j < w), d ^ j :=
    sum_labelsBelow_filter_lt_zero D M w
  have hrow : ∀ d ∈ D, powSumBelow d w ≤
      ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ d ^ j < M ∧ d ^ j < w), d ^ j := by
    intro d hd
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [powSumBelow, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, by omega, hj.2⟩
  have htot : ∑ d ∈ D, powSumBelow d w ≤
      ∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < w), labelWeight q := by
    rw [hsum]
    exact Finset.sum_le_sum hrow
  have hQ : ((w - 1 : ℕ) : ℚ) ≤ ((∑ d ∈ D, powSumBelow d w : ℕ) : ℚ) := by
    calc ((w - 1 : ℕ) : ℚ)
        ≤ ((w - 1 : ℕ) : ℚ) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
            have h0 : (0 : ℚ) ≤ ((w - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
            nlinarith
      _ = ∑ d ∈ D, ((w - 1 : ℕ) : ℚ) * (d - 1 : ℚ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ D, (powSumBelow d w : ℚ) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hpos : (0 : ℚ) < (d - 1 : ℚ) := by
              have h2' : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hD d hd
              linarith
            have hmul : ((w - 1 : ℕ) : ℚ) ≤ (powSumBelow d w : ℚ) * (d - 1 : ℚ) := by
              have hn := mul_powSumBelow_ge (hD d hd) hw1
              have hc : ((w - 1 : ℕ) : ℚ) ≤ (((d - 1) * powSumBelow d w : ℕ) : ℚ) := by
                exact_mod_cast hn
              rw [Nat.cast_mul, Nat.cast_sub (by omega),
                Nat.cast_sub (by have := hD d hd; omega)] at hc
              rw [Nat.cast_sub (by omega)]
              rw [mul_comm] at hc
              exact hc
            rw [inv_eq_one_div, mul_one_div, div_le_iff₀ hpos]
            linarith
      _ = ((∑ d ∈ D, powSumBelow d w : ℕ) : ℚ) := by simp
  have hN : w - 1 ≤ ∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < w),
      labelWeight q := by
    have hc : ((w - 1 : ℕ) : ℚ) ≤
        ((∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < w), labelWeight q : ℕ) : ℚ) := by
      have h2 : ((∑ d ∈ D, powSumBelow d w : ℕ) : ℚ) ≤
          ((∑ q ∈ (labelsBelow D 0 M).filter (fun q ↦ labelWeight q < w),
            labelWeight q : ℕ) : ℚ) := by exact_mod_cast htot
      linarith
    exact_mod_cast hc
  omega

/-! ### The zero cutoff theorem -/

theorem mem_sum_sumsOfDistinctPowers_zero {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (n : ℕ) :
    n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 := by
  have hDne : D.Nonempty := by
    rcases Finset.eq_empty_or_nonempty D with rfl | h
    · norm_num at hσ
    · exact h
  obtain ⟨d₀, hd₀⟩ := hDne
  have hd₀3 : 3 ≤ d₀ := hD d₀ hd₀
  have hlt : n < d₀ ^ n := Nat.lt_pow_self (by omega)
  have hpow1 : 1 ≤ d₀ ^ n := Nat.one_le_pow n d₀ (by omega)
  set M := d₀ ^ n + 1
  have hlabel : (d₀, n) ∈ labelsBelow D 0 M := by
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hd₀, ?_⟩, ?_, ?_⟩
    · rw [Finset.mem_range]; dsimp [M]; omega
    · exact Nat.zero_le n
    · dsimp [labelWeight, M]; omega
  have hlabel0 : (d₀, 0) ∈ labelsBelow D 0 M := by
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hd₀, ?_⟩, ?_, ?_⟩
    · rw [Finset.mem_range]; dsimp [M]; omega
    · exact Nat.zero_le 0
    · dsimp [labelWeight, M]; omega
  have hM : n ≤ ∑ q ∈ labelsBelow D 0 M, labelWeight q := by
    have h1 : d₀ ^ n ≤ ∑ q ∈ labelsBelow D 0 M, labelWeight q := by
      have h2 := Finset.single_le_sum (f := labelWeight) (fun _ _ ↦ Nat.zero_le _) hlabel
      simpa [labelWeight] using h2
    omega
  have hcover := subsetSums_cover_of_gap labelWeight (labelsBelow D 0 M)
    (fun p hp ↦ by
      have hp' := mem_labelsBelow hp
      have : 1 ≤ p.1 := by have := hD p.1 hp'.1; omega
      exact Nat.one_le_pow p.2 p.1 this)
    ⟨(d₀, 0), hlabel0, by simp [labelWeight]⟩
    (fun p hp ↦ labelsBelow_gap (fun d hd ↦ by have := hD d hd; omega) hσ hp)
    n hM
  obtain ⟨t, ht, htsum⟩ := hcover
  exact labelSums_labelsBelow_subset D 0 M ⟨t, ht, htsum⟩

/-- Erdős 124 for `k = 0`: if `σ ≥ 1` then every nonnegative integer is a sum of distinct powers,
with no gcd hypothesis. -/
theorem erdos124_zero (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 :=
  Filter.Eventually.of_forall (mem_sum_sumsOfDistinctPowers_zero hD hσ)

end Erdos124
