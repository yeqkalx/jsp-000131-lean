import Erdos124.Defs

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# Interval propagation

The deterministic backbone of the positive-cutoff argument.  Suppose the subset sums of a set `s`
of labels already cover an interval `[E, C − E]`, where `C` is the total weight of `s`.  Adding a
label of weight `w` extends the covered interval by `w` as soon as `w ≤ C' − 2E + 1`, where `C'` is
the total weight of all labels strictly below `w`.  Iterating over the labels in increasing order of
weight shows that the subset sums of `t` cover `[E, ∑_t w − E]`.

The margin condition is automatic as soon as the prefix capacity grows like `σ w` with `σ > 1`; see
`capacity_labelsBelow`.
-/

/-- Interval propagation for labelled weights. -/
theorem interval_propagation {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι) (E : ℕ)
    (hcover : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ s, w q → ∃ u ⊆ s, ∑ q ∈ u, w q = n) :
    ∀ t : Finset ι, s ⊆ t →
      (∀ p ∈ t \ s, w p + 2 * E ≤ (∑ q ∈ t.filter (fun q ↦ w q < w p), w q) + 1) →
      ∀ n, E ≤ n → n + E ≤ ∑ q ∈ t, w q → ∃ u ⊆ t, ∑ q ∈ u, w q = n := by
  intro t
  refine Finset.strongInductionOn
    (p := fun t ↦ s ⊆ t →
      (∀ p ∈ t \ s, w p + 2 * E ≤ (∑ q ∈ t.filter (fun q ↦ w q < w p), w q) + 1) →
      ∀ n, E ≤ n → n + E ≤ ∑ q ∈ t, w q → ∃ u ⊆ t, ∑ q ∈ u, w q = n) t ?_
  intro t ih hst hmargin n hnE hnT
  by_cases hts : t \ s = ∅
  · have hteq : t = s := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hts) hst
    subst hteq
    exact hcover n hnE hnT
  · obtain ⟨p, hp, hpmax⟩ :=
      Finset.exists_max_image (t \ s) w (Finset.ne_empty_iff_nonempty.mp hts)
    have hpT : p ∈ t := (Finset.mem_sdiff.mp hp).1
    have hps : p ∉ s := (Finset.mem_sdiff.mp hp).2
    set t' := t.erase p
    have ht'sub : t' ⊂ t := Finset.erase_ssubset hpT
    have hst' : s ⊆ t' := fun q hq ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hps (h ▸ hq), hst hq⟩
    have hmargin' : ∀ q ∈ t' \ s,
        w q + 2 * E ≤ (∑ r ∈ t'.filter (fun r ↦ w r < w q), w r) + 1 := by
      intro q hq
      have hqT : q ∈ t := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hq).1
      have hqS : q ∉ s := (Finset.mem_sdiff.mp hq).2
      have hqdiff : q ∈ t \ s := Finset.mem_sdiff.mpr ⟨hqT, hqS⟩
      have h1 := hmargin q hqdiff
      have hmax := hpmax q hqdiff
      have hsub : t.filter (fun r ↦ w r < w q) ⊆ t'.filter (fun r ↦ w r < w q) := by
        intro r hr
        simp only [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_erase.mpr ⟨?_, hr.1⟩, hr.2⟩
        rintro rfl
        omega
      have h2 : ∑ r ∈ t.filter (fun r ↦ w r < w q), w r ≤
          ∑ r ∈ t'.filter (fun r ↦ w r < w q), w r := Finset.sum_le_sum_of_subset hsub
      omega
    have iht := ih t' ht'sub hst' hmargin'
    have hsum : ∑ q ∈ t, w q = ∑ q ∈ t', w q + w p := by
      rw [← Finset.add_sum_erase t w hpT, add_comm]
    by_cases hn' : n + E ≤ ∑ q ∈ t', w q
    · obtain ⟨u, hut, hu⟩ := iht n hnE hn'
      exact ⟨u, hut.trans (Finset.erase_subset p t), hu⟩
    · have hpm : w p + 2 * E ≤ ∑ q ∈ t', w q + 1 := by
        have h1 := hmargin p hp
        have h2 : ∑ r ∈ t.filter (fun r ↦ w r < w p), w r ≤ ∑ q ∈ t', w q := by
          refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
          simp only [Finset.mem_filter] at hr
          refine Finset.mem_erase.mpr ⟨?_, hr.1⟩
          rintro rfl
          simp at hr
        omega
      have hn1 : E ≤ n - w p := by omega
      have hn2 : n - w p + E ≤ ∑ q ∈ t', w q := by omega
      obtain ⟨u, hut, hu⟩ := iht (n - w p) hn1 hn2
      refine ⟨insert p u, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hpT
        · exact Finset.mem_of_mem_erase (hut hr)
      · rw [Finset.sum_insert (fun h ↦ Finset.notMem_erase p t (hut h)), hu]
        omega

/-! ### Capacity of a row with a cutoff -/

/-- The sum of the powers of `d` in `[d^k, w)`. -/
def powSumFrom (d k w : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (w + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < w), d ^ j

theorem mul_sum_Ico_pow (d k J : ℕ) (hd : 1 ≤ d) (hk : k ≤ J) :
    (d - 1) * ∑ j ∈ Finset.Ico k (J + 1), d ^ j + d ^ k = d ^ (J + 1) := by
  induction J generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hIco : Finset.Ico 0 1 = {0} := by decide
    rw [hIco, Finset.sum_singleton, pow_zero, pow_one, mul_one]
    exact Nat.sub_add_cancel hd
  | succ J ih =>
    rcases eq_or_lt_of_le hk with rfl | hk'
    · have hIco : Finset.Ico (J + 1) (J + 2) = {J + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hIco, Finset.sum_singleton]
      have h : (d - 1) * d ^ (J + 1) + d ^ (J + 1) = ((d - 1) + 1) * d ^ (J + 1) := by ring
      rw [h, Nat.sub_add_cancel hd, mul_comm, ← pow_succ]
    · have hkJ : k ≤ J := by omega
      have hsplit : ∑ j ∈ Finset.Ico k (J + 2), d ^ j =
          ∑ j ∈ Finset.Ico k (J + 1), d ^ j + d ^ (J + 1) :=
        Finset.sum_Ico_succ_top hk (fun j ↦ d ^ j)
      calc (d - 1) * ∑ j ∈ Finset.Ico k (J + 2), d ^ j + d ^ k
          = (d - 1) * ∑ j ∈ Finset.Ico k (J + 1), d ^ j + (d - 1) * d ^ (J + 1) + d ^ k := by
              rw [hsplit, mul_add]
        _ = ((d - 1) * ∑ j ∈ Finset.Ico k (J + 1), d ^ j + d ^ k) + (d - 1) * d ^ (J + 1) := by
              ring
        _ = d ^ (J + 1) + (d - 1) * d ^ (J + 1) := by rw [ih k hkJ]
        _ = ((d - 1) + 1) * d ^ (J + 1) := by ring
        _ = d ^ (J + 2) := by rw [Nat.sub_add_cancel hd, mul_comm, ← pow_succ]

/-- The powers of `d` in `[d^k, w)` have total weight at least `(w − d^k)/(d−1)`. -/
theorem mul_powSumFrom_ge {d w : ℕ} (k : ℕ) (hd : 2 ≤ d) (hw : 1 ≤ w) :
    w - d ^ k ≤ (d - 1) * powSumFrom d k w := by
  rcases eq_or_lt_of_le hw with rfl | hw'
  · have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    omega
  · set J := Nat.log d (w - 1)
    by_cases hk : k ≤ J
    · have hJw : J < w := by
        have h1 : J < d ^ J := Nat.lt_pow_self (by omega)
        have h2 : d ^ J ≤ w - 1 := Nat.pow_log_le_self d (by omega)
        omega
      have hsub : Finset.Ico k (J + 1) ⊆
          (Finset.range (w + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < w) := by
        intro j hj
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨by omega, hj.1, ?_⟩
        have h1 : d ^ j ≤ d ^ J := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : d ^ J ≤ w - 1 := Nat.pow_log_le_self d (by omega)
        omega
      have hle : ∑ j ∈ Finset.Ico k (J + 1), d ^ j ≤ powSumFrom d k w :=
        Finset.sum_le_sum_of_subset hsub
      have hmul : (d - 1) * ∑ j ∈ Finset.Ico k (J + 1), d ^ j ≤ (d - 1) * powSumFrom d k w :=
        Nat.mul_le_mul_left _ hle
      have hid := mul_sum_Ico_pow d k J (by omega) hk
      have hlt : w - 1 < d ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) (w - 1)
      omega
    · have hwk : w ≤ d ^ k := by
        have hlt : w - 1 < d ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) (w - 1)
        have h1 : d ^ (J + 1) ≤ d ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega

/-- The capacity of the labels below `M` is at least `M σ − ∑_d d^k/(d−1)`. -/
theorem capacity_labelsBelow {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (k M : ℕ) (hM : 1 ≤ M) :
    (M : ℚ) * (∑ d ∈ D, (d - 1 : ℚ)⁻¹) - ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹ ≤
      ((∑ q ∈ labelsBelow D k M, labelWeight q : ℕ) : ℚ) := by
  have hsum : ∑ q ∈ labelsBelow D k M, labelWeight q = ∑ d ∈ D, powSumFrom d k M := by
    simpa [labelWeight, powSumFrom] using (sum_labelsBelow D k M (fun d j ↦ d ^ j))
  have hrow : ∀ d ∈ D, ((M : ℚ) - (d ^ k : ℚ)) * (d - 1 : ℚ)⁻¹ ≤ (powSumFrom d k M : ℚ) := by
    intro d hd
    have hpos : (0 : ℚ) < (d - 1 : ℚ) := by
      have h2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hD d hd
      linarith
    by_cases hk : d ^ k ≤ M
    · have hn := mul_powSumFrom_ge k (hD d hd) hM
      have hc : ((M - d ^ k : ℕ) : ℚ) ≤ ((d - 1 : ℕ) : ℚ) * (powSumFrom d k M : ℚ) := by
        exact_mod_cast hn
      rw [Nat.cast_sub hk, Nat.cast_sub (by have := hD d hd; omega), Nat.cast_pow] at hc
      rw [inv_eq_one_div, mul_one_div, div_le_iff₀ hpos]
      rw [mul_comm] at hc
      exact hc
    · have hk' : (M : ℚ) ≤ (d ^ k : ℚ) := by exact_mod_cast le_of_not_ge hk
      have h0 : (0 : ℚ) ≤ (powSumFrom d k M : ℚ) := Nat.cast_nonneg _
      have hneg : ((M : ℚ) - (d ^ k : ℚ)) * (d - 1 : ℚ)⁻¹ ≤ 0 := by
        have h1 : ((M : ℚ) - (d ^ k : ℚ)) ≤ 0 := by linarith
        have h2 : (0 : ℚ) ≤ (d - 1 : ℚ)⁻¹ := by positivity
        nlinarith
      linarith
  rw [hsum, Nat.cast_sum]
  calc (M : ℚ) * (∑ d ∈ D, (d - 1 : ℚ)⁻¹) - ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹
      = ∑ d ∈ D, ((M : ℚ) - (d ^ k : ℚ)) * (d - 1 : ℚ)⁻¹ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ ∑ d ∈ D, (powSumFrom d k M : ℚ) := Finset.sum_le_sum hrow

/-! ### The deterministic reduction -/

/-- If for some `Y` the labels below `Y` have subset sums covering `[E, C_k(Y) − E]`, and every
further label satisfies the propagation margin, then all sufficiently large integers are
representable. -/
theorem eventually_of_cap_cover {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hDne : D.Nonempty)
    (k E Y : ℕ)
    (hcap : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n)
    (hmargin : ∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨d₀, hd₀⟩ := hDne
  have hd₀2 : 2 ≤ d₀ := hD d₀ hd₀
  refine Filter.eventually_atTop.mpr ⟨E, fun n hn ↦ ?_⟩
  set j := n + E + k
  have hjlt : j < d₀ ^ j := Nat.lt_pow_self (by omega)
  set M := max Y (d₀ ^ j)
  have hMY : Y ≤ M := le_max_left _ _
  have hMpow : d₀ ^ j ≤ M := le_max_right _ _
  have hlabel : (d₀, j) ∈ labelsBelow D k (M + 1) := by
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hd₀, ?_⟩, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · dsimp; omega
    · dsimp [labelWeight]; omega
  have hcapM : n + E ≤ ∑ q ∈ labelsBelow D k (M + 1), labelWeight q := by
    have h1 : d₀ ^ j ≤ ∑ q ∈ labelsBelow D k (M + 1), labelWeight q := by
      have h2 := Finset.single_le_sum (f := labelWeight) (fun _ _ ↦ Nat.zero_le _) hlabel
      simpa [labelWeight] using h2
    omega
  have hsub : labelsBelow D k Y ⊆ labelsBelow D k (M + 1) := by
    intro p hp
    have hp' := mem_labelsBelow hp
    have hp2 : p.2 < Y + 1 := by
      unfold labelsBelow at hp
      exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp'.1, ?_⟩, hp'.2.1, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  have hmarginM : ∀ p ∈ labelsBelow D k (M + 1) \ labelsBelow D k Y,
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1 := by
    intro p hp
    have hpT := mem_labelsBelow (Finset.mem_sdiff.mp hp).1
    have hpS : p ∉ labelsBelow D k Y := (Finset.mem_sdiff.mp hp).2
    have hYle : Y ≤ labelWeight p := by
      by_contra hlt
      apply hpS
      have hwlt : labelWeight p < Y := by omega
      have h2 : p.2 < p.1 ^ p.2 := Nat.lt_pow_self (by have := hD p.1 hpT.1; omega)
      rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hpT.1, ?_⟩, hpT.2.1, ?_⟩
      · rw [Finset.mem_range]
        dsimp [labelWeight] at hwlt
        omega
      · exact hwlt
    exact hmargin M hMY p (Finset.mem_sdiff.mp hp).1 hYle
  have hcover := interval_propagation labelWeight (labelsBelow D k Y) E hcap
    (labelsBelow D k (M + 1)) hsub hmarginM n hn hcapM
  obtain ⟨u, hut, hu⟩ := hcover
  exact labelSums_labelsBelow_subset D k (M + 1) ⟨u, hut, hu⟩

/-! ### The prefix of a label -/

theorem sum_labelsBelow_filter_lt (D : Finset ℕ) (k M w : ℕ) :
    ∑ p ∈ (labelsBelow D k M).filter (fun p ↦ labelWeight p < w), labelWeight p =
      ∑ d ∈ D, ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < M ∧ d ^ j < w),
        d ^ j := by
  unfold labelsBelow
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labelWeight, Prod.fst, Prod.snd]
  by_cases h1 : k ≤ j <;> by_cases h2 : d ^ j < M <;> by_cases h3 : d ^ j < w <;>
    simp [h1, h2, h3]

/-- The labels strictly below a weight `w` contain the full rows below `w`. -/
theorem prefix_ge_powSumFrom {D : Finset ℕ} (k M w : ℕ) (hw : w ≤ M) :
    ∑ d ∈ D, powSumFrom d k w ≤
      ∑ p ∈ (labelsBelow D k M).filter (fun p ↦ labelWeight p < w), labelWeight p := by
  rw [sum_labelsBelow_filter_lt]
  refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  simp only [powSumFrom, Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨by omega, hj.2.1, by omega, hj.2.2⟩

/-- If `σ > 1` then the propagation margin holds for every sufficiently large label. -/
theorem margin_of_sigma_gt_one {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (k E : ℕ)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    ∃ Y₀ : ℕ, ∀ M : ℕ, Y₀ ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y₀ ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1 := by
  set σ := ∑ d ∈ D, (d - 1 : ℚ)⁻¹
  set B := ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹
  have hσ1 : 0 < σ - 1 := by linarith
  obtain ⟨Y₀, hY₀⟩ := exists_nat_gt ((B + 2 * (E : ℚ) - 1) / (σ - 1))
  refine ⟨Y₀, fun M hM p hp hYp ↦ ?_⟩
  have hp' := mem_labelsBelow hp
  set w := labelWeight p
  have hw1 : 1 ≤ w := Nat.one_le_pow p.2 p.1 (by have := hD p.1 hp'.1; omega)
  have hpref : ∑ d ∈ D, powSumFrom d k w ≤
      ∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w), labelWeight q :=
    prefix_ge_powSumFrom k (M + 1) w (by omega)
  have hcap : (w : ℚ) * σ - B ≤ ((∑ q ∈ labelsBelow D k w, labelWeight q : ℕ) : ℚ) :=
    capacity_labelsBelow hD k w hw1
  have hcap' : (w : ℚ) * σ - B ≤
      ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
        labelWeight q : ℕ) : ℚ) := by
    have h1 : ((∑ d ∈ D, powSumFrom d k w : ℕ) : ℚ) ≤
        ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
          labelWeight q : ℕ) : ℚ) := by exact_mod_cast hpref
    have h2 : ((∑ q ∈ labelsBelow D k w, labelWeight q : ℕ) : ℚ) =
        ((∑ d ∈ D, powSumFrom d k w : ℕ) : ℚ) := by
      congr 1
      simpa [labelWeight, powSumFrom] using (sum_labelsBelow D k w (fun d j ↦ d ^ j))
    linarith
  have hmul : (w : ℚ) * (σ - 1) > B + 2 * (E : ℚ) - 1 := by
    have h1 : (Y₀ : ℚ) * (σ - 1) > B + 2 * (E : ℚ) - 1 := by
      have h2 : (B + 2 * (E : ℚ) - 1) / (σ - 1) < (Y₀ : ℚ) := hY₀
      rwa [div_lt_iff₀ hσ1] at h2
    have h3 : (Y₀ : ℚ) ≤ (w : ℚ) := by exact_mod_cast hYp
    nlinarith
  have hQ : (w : ℚ) + 2 * (E : ℚ) ≤
      ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
        labelWeight q : ℕ) : ℚ) + 1 := by linarith
  exact_mod_cast hQ

/-- For `σ > 1` the whole problem reduces to the cap-cover statement: the subset sums of the
labels below `Y` cover `[E, C_k(Y) − E]` for all sufficiently large `Y`. -/
theorem eventually_of_cap_cover_sigma_gt_one {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d)
    (hDne : D.Nonempty) (k E : ℕ) (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hcap : ∀ᶠ Y in atTop, ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨Y₀, hY₀⟩ := margin_of_sigma_gt_one hD k E hσ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcap
  set Y := max Y₀ N
  refine eventually_of_cap_cover hD hDne k E Y (hN Y (le_max_right _ _)) ?_
  intro M hM p hp hYp
  exact hY₀ M (le_trans (le_max_left _ _) hM) p hp (le_trans (le_max_left _ _) hYp)

end Erdos124
