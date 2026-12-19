import Erdos124.Defs
import Erdos124.Propagation
import Erdos124.Paper.Sec27_Transfer

/-!
# Section 27: the future surplus for every valid tuple

This file proves the *future surplus* hypothesis of `Sec27Data` (see
`Erdos124/Paper/Sec27_Transfer.lean`), i.e. the conclusion of the analytic
"double-fixed Matveev bound" step of §27.3 of `paper/Powers.tex`:

* `hsurplus_of_sigma_gt_one` — for `σ(D) > 1` the surplus is supplied by the
  term `w (σ − 1)` alone, so the statement is elementary and unconditional.
* `hsurplus_of_overshoot` — for `σ(D) = 1` the surplus is supplied by the
  overshoot `nextPow d w − w` of the rows; the reduction from the uniform
  overshoot estimate to the surplus hypothesis is unconditional.
* `overshoot_of_two_log` — the uniform overshoot estimate itself, deduced from
  a single logarithmic-form input for two multiplicatively independent
  primitive bases drawn from a fixed finite set (`TwoLogOn S C`).  This is
  exactly the first conclusion of `Erdos124.External.two_log_lower_bound`,
  with the constant made uniform over the finitely many pairs of `S`.
* `hsurplus_of_two_log` — the final statement, conditional only on
  `TwoLogOn S C`.

The logarithmic-form input is isolated as the explicit hypothesis `TwoLogOn`
because a *single* exponent cannot work for all pairs of primitive bases
(`|log a − log b| → 0` as `a ≈ b` grow), while the set of bases occurring for a
fixed `D` is finite.  `Erdos124/Paper/Sec27_Matveev.lean` discharges it from
`Erdos124.External.two_log_lower_bound`, so the surplus hypothesis is available
unconditionally.

All the deterministic reductions (prefix capacity, growth of
`w (2 + log w)^{−C}`, uniform choice of `δ` and `N`) are proved here without
any `sorry`, `admit`, custom axiom or `native_decide`.
-/

open Filter
open scoped BigOperators Pointwise

noncomputable section

namespace Erdos124
namespace Paper
namespace Surplus

/-! ## Primitive bases -/

/-- A natural number which is a proper power `a^k` with `a ≥ 2`, `k ≥ 2`. -/
def IsProperPower (n : ℕ) : Prop :=
  ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ n = a ^ k

/-- A primitive base is an integer `≥ 2` which is not a proper power. -/
def IsPrim (b : ℕ) : Prop := 2 ≤ b ∧ ¬ IsProperPower b

/-- Every integer `n ≥ 2` has a primitive root representation `n = b^k`, `k ≥ 1`. -/
theorem exists_prim_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ b k : ℕ, IsPrim b ∧ 1 ≤ k ∧ n = b ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpp : IsProperPower n
    · rcases hpp with ⟨a, k, ha, hk, rfl⟩
      have han : a < a ^ k := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      rcases ih a han (by omega) with ⟨b, e, hb, he, rfl⟩
      have hek : 1 ≤ e * k := by
        have : 0 < e * k := Nat.mul_pos (by omega) (by omega)
        omega
      exact ⟨b, e * k, hb, hek, by rw [pow_mul]⟩
    · exact ⟨n, 1, ⟨hn, hpp⟩, le_rfl, (pow_one n).symm⟩

/-- Uniqueness of the primitive root. -/
theorem prim_root_unique {b b' k l : ℕ} (hb : IsPrim b) (hb' : IsPrim b')
    (hk : 1 ≤ k) (hl : 1 ≤ l) (h : b ^ k = b' ^ l) : b = b' := by
  have hmn : k ≠ 0 ∨ l ≠ 0 := Or.inl (by omega)
  obtain ⟨c, hb_pow, hb'_pow⟩ :=
    Nat.exists_eq_pow_of_pow_eq_pow (a := b) (b := b') (m := k) (n := l) hmn h
  have hc2 : 2 ≤ c := by
    by_contra hc
    have hc1 : c ≤ 1 := by omega
    have hb2 : 2 ≤ b := hb.1
    have hle : c ^ (l / Nat.gcd k l) ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
      · rcases Nat.eq_zero_or_pos (l / Nat.gcd k l) with h0 | h0 <;> simp [h0]
      · simp
    rw [hb_pow] at hb2
    omega
  have hexp : l / Nat.gcd k l = 1 := by
    by_contra hne
    have hpos : 0 < l / Nat.gcd k l :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l))
        (Nat.gcd_pos_of_pos_right k (by omega))
    have hge : 2 ≤ l / Nat.gcd k l := by omega
    exact hb.2 ⟨c, l / Nat.gcd k l, hc2, hge, hb_pow⟩
  have hb_eq_c : b = c := by simpa [hexp] using hb_pow
  have hexp' : k / Nat.gcd k l = 1 := by
    by_contra hne
    have hpos : 0 < k / Nat.gcd k l :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k l))
        (Nat.gcd_pos_of_pos_left l (by omega))
    have hge : 2 ≤ k / Nat.gcd k l := by omega
    exact hb'.2 ⟨c, k / Nat.gcd k l, hc2, hge, hb'_pow⟩
  subst hb_eq_c
  simpa [hexp'] using hb'_pow.symm

/-! ## The first power of a base above a threshold -/

/-- `nextPow d w` is the first power `d ^ j` with `d ^ j ≥ w`. -/
def nextPow (d w : ℕ) : ℕ := d ^ Nat.clog d w

theorem le_nextPow {d w : ℕ} (hd : 1 < d) : w ≤ nextPow d w := by
  unfold nextPow
  exact (Nat.clog_le_iff_le_pow hd).1 le_rfl

/-- The sum of the powers of `d` in `[d^k, w)` is the geometric sum up to `clog`. -/
theorem powSumFrom_eq_sum_Ico {d k w : ℕ} (hd : 1 < d) :
    powSumFrom d k w = ∑ j ∈ Finset.Ico k (Nat.clog d w), d ^ j := by
  unfold powSumFrom
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨_, hkj, hpow⟩
    exact ⟨hkj, (Nat.lt_clog_iff_pow_lt hd).mpr hpow⟩
  · rintro ⟨hkj, hjlt⟩
    have hpow : d ^ j < w := (Nat.lt_clog_iff_pow_lt hd).mp hjlt
    refine ⟨?_, hkj, hpow⟩
    have : j < d ^ j := Nat.lt_pow_self hd
    omega

/-- `(d − 1) · powSumFrom d k w + d^k ≥ nextPow d w`. -/
theorem nextPow_le_mul_powSumFrom_add {d k w : ℕ} (hd : 1 < d) :
    nextPow d w ≤ (d - 1) * powSumFrom d k w + d ^ k := by
  unfold nextPow
  rw [powSumFrom_eq_sum_Ico hd]
  by_cases hk : k < Nat.clog d w
  · have hJ : k ≤ Nat.clog d w - 1 := by omega
    have h1 := mul_sum_Ico_pow d k (Nat.clog d w - 1) (by omega) hJ
    have h2 : Nat.clog d w - 1 + 1 = Nat.clog d w := by omega
    rw [h2] at h1
    exact h1.ge
  · have hsub : Finset.Ico k (Nat.clog d w) = ∅ :=
      Finset.Ico_eq_empty_iff.mpr (by omega)
    rw [hsub, Finset.sum_empty, mul_zero, zero_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ## The prefix capacity is the overshoot surplus -/

/-- The prefix capacity of the labels below `w` is at least the sum of the row
capacities `(nextPow d w − d^k)/(d − 1)`. -/
theorem prefixCapacity_ge_nextPow {D : Finset ℕ} (hD : ∀ d ∈ D, 1 < d) (k M w : ℕ)
    (hw : w ≤ M + 1) :
    ∑ d ∈ D, ((nextPow d w : ℝ) - (d : ℝ) ^ k) / ((d : ℝ) - 1) ≤
      (Transfer.prefixCapacity D k M w : ℝ) := by
  have h1 : ∑ d ∈ D, powSumFrom d k w ≤ Transfer.prefixCapacity D k M w :=
    prefix_ge_powSumFrom k (M + 1) w hw
  have h1' : ((∑ d ∈ D, powSumFrom d k w : ℕ) : ℝ) ≤
      (Transfer.prefixCapacity D k M w : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sum] at h1'
  refine le_trans (Finset.sum_le_sum fun d hd ↦ ?_) h1'
  have hd' : 1 < d := hD d hd
  have hpos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd'
    linarith
  have h2 : nextPow d w ≤ (d - 1) * powSumFrom d k w + d ^ k :=
    nextPow_le_mul_powSumFrom_add hd'
  have h3 : (nextPow d w : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * (powSumFrom d k w : ℝ) + ((d ^ k : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h4 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have h5 : ((d ^ k : ℕ) : ℝ) = (d : ℝ) ^ k := by push_cast; rfl
  rw [h4, h5] at h3
  rw [div_le_iff₀ hpos]
  linarith

/-- The prefix capacity in surplus form. -/
theorem prefixCapacity_ge_surplus {D : Finset ℕ} (hD : ∀ d ∈ D, 1 < d) (k M w : ℕ)
    (hw : w ≤ M + 1) :
    (∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) +
        (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) -
        (∑ d ∈ D, (d : ℝ) ^ k / ((d : ℝ) - 1)) ≤
      (Transfer.prefixCapacity D k M w : ℝ) := by
  have heq :
      (∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) +
          (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) -
          (∑ d ∈ D, (d : ℝ) ^ k / ((d : ℝ) - 1)) =
        ∑ d ∈ D, ((nextPow d w : ℝ) - (d : ℝ) ^ k) / ((d : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact prefixCapacity_ge_nextPow hD k M w hw

/-! ## Growth of `w (2 + log w)^{−C}` -/

/-- For every `C > 0` the function `w (2 + log w)^{−C}` eventually dominates
`w^{1/2}`, and in particular tends to `+∞`. -/
theorem exists_pow_log_le_rpow {C : ℝ} (hC : 0 < C) :
    ∃ W₀ : ℝ, ∀ x : ℝ, W₀ ≤ x → (2 + Real.log x) ^ C ≤ x ^ (1 / 2 : ℝ) := by
  set β : ℝ := 1 / (4 * C)
  have hβ : 0 < β := by positivity
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (max 2 (1 + 4 * C))))
  refine ⟨max W₁ 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxW : W₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxp : 0 ≤ x := by linarith
  have hβx : max 2 (1 + 4 * C) ≤ x ^ β := hW₁ x hxW
  have h2 : 2 ≤ x ^ β := le_trans (le_max_left _ _) hβx
  have h1' : 1 + 4 * C ≤ x ^ β := le_trans (le_max_right _ _) hβx
  have hlog : Real.log x ≤ x ^ β / β := Real.log_le_rpow_div hxp hβ
  have hdiv : x ^ β / β = 4 * C * x ^ β := by
    have hβeq : β = 1 / (4 * C) := rfl
    rw [hβeq]
    have hC0 : (4 * C : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum : 2 + Real.log x ≤ x ^ (2 * β) := by
    calc 2 + Real.log x ≤ x ^ β + 4 * C * x ^ β := by linarith
      _ = (1 + 4 * C) * x ^ β := by ring
      _ ≤ x ^ β * x ^ β := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hxp β)
      _ = x ^ (2 * β) := by
          rw [← Real.rpow_add (by linarith : 0 < x)]
          congr 1
          ring
  have h2β : 2 * β = 1 / (2 * C) := by
    have hβeq : β = 1 / (4 * C) := rfl
    have hC0 : (4 * C : ℝ) ≠ 0 := by positivity
    rw [hβeq]
    field_simp
    ring
  have hbase : 0 ≤ 2 + Real.log x := by
    have := Real.log_nonneg hx1
    linarith
  calc (2 + Real.log x) ^ C ≤ (x ^ (1 / (2 * C))) ^ C :=
        Real.rpow_le_rpow hbase (by rw [← h2β]; exact hsum) hC.le
    _ = x ^ ((1 / (2 * C)) * C) := (Real.rpow_mul hxp _ _).symm
    _ = x ^ (1 / 2 : ℝ) := by
        congr 1
        have hC0 : (2 * C : ℝ) ≠ 0 := by positivity
        field_simp

/-! ## The logarithmic-form input -/

/-- Matveev's theorem for two multiplicatively independent integers, in the
form used below: a single exponent `C` works for every pair of distinct
primitive bases *inside a fixed finite set `S`*.  This is the first conclusion
of `Erdos124.External.two_log_lower_bound`, made uniform over the finitely many
pairs of `S`.

The restriction to a finite set is essential: no single `C` works for all
pairs of primitive bases, since `|log a − log b| → 0` for large `a ≈ b`.  In
the application `S` is the set of primitive roots of the elements of `D`, which
is finite.  `Erdos124/Paper/Sec27_Matveev.lean` discharges this hypothesis. -/
def TwoLogOn (S : Finset ℕ) (C : ℝ) : Prop :=
  ∀ a b : ℕ, a ∈ S → b ∈ S → IsPrim a → IsPrim b → a ≠ b →
    ∀ (p q : ℤ) (M : ℕ), (p ≠ 0 ∨ q ≠ 0) →
    |(p : ℝ)| ≤ (M : ℝ) → |(q : ℝ)| ≤ (M : ℝ) →
    (2 + (M : ℝ)) ^ (-C) ≤
      |(p : ℝ) * Real.log (a : ℝ) - (q : ℝ) * Real.log (b : ℝ)|

/-- **The gap lemma.**  Assuming `TwoLogOn S C`, the difference between two
nearby powers of two distinct primitive bases `b₁ ≠ b₂` of `S` is bounded below
by `c · (smaller power) · (2 + log)^(−C)`, with a constant `c > 0` that is
*uniform* in the bases and in the slack `E ≤ Emax`.

The parameter `E` is the slack in the exponent: the hypothesis
`b₁ ^ (m − E) < b₂ ^ f` guarantees `m ≤ E + log w / log b₁`.  In the application
`E` is the exponent of the row base `d₁ = b₁ ^ E`. -/
theorem gap_of_two_log {C : ℝ} (hC : 0 < C) {S : Finset ℕ} (hunif : TwoLogOn S C) (Emax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b₁ b₂ E : ℕ,
      b₁ ∈ S → b₂ ∈ S → IsPrim b₁ → IsPrim b₂ → b₁ ≠ b₂ → 1 ≤ E → E ≤ Emax →
      ∀ f m : ℕ, 1 ≤ f → E ≤ m →
      b₁ ^ (m - E) < b₂ ^ f → b₂ ^ f ≤ b₁ ^ m →
        c * ((b₂ ^ f : ℕ) : ℝ) * (2 + Real.log ((b₂ ^ f : ℕ) : ℝ)) ^ (-C) ≤
          ((b₁ ^ m : ℕ) : ℝ) - ((b₂ ^ f : ℕ) : ℝ) := by
  set L0 : ℝ := Real.log 2
  have hL0 : 0 < L0 := Real.log_pos (by norm_num)
  set K : ℝ := (Emax : ℝ) + 2 / L0 + 1
  have hK : 0 < K := by positivity
  refine ⟨(2 + K) ^ (-C), Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  intro b₁ b₂ E hb₁S hb₂S hb₁ hb₂ hne hE hEmax f m hf hm hlt hle
  set L₁ : ℝ := Real.log (b₁ : ℝ)
  set L₂ : ℝ := Real.log (b₂ : ℝ)
  have hb₁2 : 2 ≤ b₁ := hb₁.1
  have hb₂2 : 2 ≤ b₂ := hb₂.1
  have hL₁ : 0 < L₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < b₁))
  have hL₂ : 0 < L₂ := Real.log_pos (by exact_mod_cast (by omega : 1 < b₂))
  have hL₁ge : L0 ≤ L₁ := Real.log_le_log (by norm_num) (by exact_mod_cast hb₁2)
  have hL₂ge : L0 ≤ L₂ := Real.log_le_log (by norm_num) (by exact_mod_cast hb₂2)
  set w : ℕ := b₂ ^ f
  set wr : ℝ := (w : ℝ)
  have hw2 : 2 ≤ w := by
    calc 2 ≤ b₂ := hb₂2
      _ = b₂ ^ 1 := (pow_one b₂).symm
      _ ≤ b₂ ^ f := Nat.pow_le_pow_right (by omega) hf
  have hwr : 0 < wr := by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    dsimp [wr]; linarith
  have hbf : wr = (b₂ : ℝ) ^ f := by simp [wr, w]
  have hlogw : Real.log wr = (f : ℝ) * L₂ := by rw [hbf, Real.log_pow]
  have hlogw_pos : 0 < Real.log wr := by
    rw [hlogw]; positivity
  have hlogw_nn : 0 ≤ Real.log wr := hlogw_pos.le
  have hbm : ((b₁ ^ m : ℕ) : ℝ) = (b₁ : ℝ) ^ m := by push_cast; rfl
  -- upper bounds on the exponents, in terms of `log w`
  have h1lt : ((b₁ : ℝ) ^ (m - E)) < (b₂ : ℝ) ^ f := by exact_mod_cast hlt
  have hm_bound : (m : ℝ) ≤ (Emax : ℝ) + Real.log wr / L0 := by
    have h2 : Real.log ((b₁ : ℝ) ^ (m - E)) < Real.log ((b₂ : ℝ) ^ f) :=
      Real.log_lt_log (pow_pos (by exact_mod_cast (by omega : 0 < b₁)) _) h1lt
    rw [Real.log_pow, Real.log_pow] at h2
    have h3 : ((m - E : ℕ) : ℝ) * L₁ < Real.log wr := by
      rw [hlogw]; exact h2
    rw [Nat.cast_sub hm] at h3
    have h4 : (m : ℝ) - (E : ℝ) < Real.log wr / L₁ := (lt_div_iff₀ hL₁).2 h3
    have h5 : Real.log wr / L₁ ≤ Real.log wr / L0 :=
      div_le_div_of_nonneg_left hlogw_nn hL0 hL₁ge
    have hEc : (E : ℝ) ≤ (Emax : ℝ) := by exact_mod_cast hEmax
    linarith
  have hf_eq : (f : ℝ) = Real.log wr / L₂ := by
    rw [eq_div_iff (ne_of_gt hL₂), hlogw]
  have hf_bound : (f : ℝ) ≤ Real.log wr / L0 := by
    rw [hf_eq]
    exact div_le_div_of_nonneg_left hlogw_nn hL0 hL₂ge
  set M : ℕ := max m f
  have hM_bound : 2 + (M : ℝ) ≤ (2 + K) * (2 + Real.log wr) := by
    have hMf : (M : ℝ) ≤ (m : ℝ) + (f : ℝ) := by
      have : max m f ≤ m + f := by omega
      exact_mod_cast this
    have h1 : (M : ℝ) ≤ (Emax : ℝ) + 2 * Real.log wr / L0 := by
      calc (M : ℝ) ≤ (m : ℝ) + (f : ℝ) := hMf
        _ ≤ ((Emax : ℝ) + Real.log wr / L0) + Real.log wr / L0 := by
              linarith [hm_bound, hf_bound]
        _ = (Emax : ℝ) + 2 * Real.log wr / L0 := by ring
    have hK2 : (2 + K) * (2 + Real.log wr) =
        ((Emax : ℝ) + 2 * Real.log wr / L0 + 2) +
          (4 + 3 * Real.log wr + (Emax : ℝ) + 4 / L0 + (Emax : ℝ) * Real.log wr) := by
      dsimp [K]; ring
    rw [hK2]
    have hnn : 0 ≤ 4 + 3 * Real.log wr + (Emax : ℝ) + 4 / L0 + (Emax : ℝ) * Real.log wr := by
      have : 0 ≤ (Emax : ℝ) := Nat.cast_nonneg Emax
      positivity
    linarith
  -- Matveev
  have hpM : |((m : ℤ) : ℝ)| ≤ (M : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
    exact_mod_cast (le_max_left m f)
  have hqM : |((f : ℤ) : ℝ)| ≤ (M : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg f)]
    exact_mod_cast (le_max_right m f)
  have hne0 : (m : ℤ) ≠ 0 ∨ (f : ℤ) ≠ 0 := Or.inr (by omega)
  have hlow' : (2 + (M : ℝ)) ^ (-C) ≤ |(m : ℝ) * L₁ - (f : ℝ) * L₂| := by
    have := hunif b₁ b₂ hb₁S hb₂S hb₁ hb₂ hne (m : ℤ) (f : ℤ) M hne0 hpM hqM
    simpa only [Int.cast_natCast] using this
  -- the linear form is `log (1 + ε / w)`
  set ε : ℝ := ((b₁ ^ m : ℕ) : ℝ) - wr
  have hε : 0 ≤ ε := by
    have : (w : ℝ) ≤ ((b₁ ^ m : ℕ) : ℝ) := by exact_mod_cast hle
    dsimp [ε, wr]; linarith
  have hlog_eq : (m : ℝ) * L₁ - (f : ℝ) * L₂ = Real.log (1 + ε / wr) := by
    have hdiv : (b₁ : ℝ) ^ m / (b₂ : ℝ) ^ f = 1 + ε / wr := by
      rw [← hbm, ← hbf]
      have hwr0 : wr ≠ 0 := ne_of_gt hwr
      dsimp [ε]
      field_simp
      ring
    have hne1 : (b₁ : ℝ) ^ m ≠ 0 :=
      pow_ne_zero m (by exact_mod_cast (by omega : b₁ ≠ 0))
    have hne2 : (b₂ : ℝ) ^ f ≠ 0 :=
      pow_ne_zero f (by exact_mod_cast (by omega : b₂ ≠ 0))
    rw [← hdiv, Real.log_div hne1 hne2, Real.log_pow, Real.log_pow]
  have hlog_pos : 0 ≤ Real.log (1 + ε / wr) := by
    apply Real.log_nonneg
    have : 0 ≤ ε / wr := div_nonneg hε hwr.le
    linarith
  have habs : |(m : ℝ) * L₁ - (f : ℝ) * L₂| = Real.log (1 + ε / wr) := by
    rw [hlog_eq, abs_of_nonneg hlog_pos]
  have hlog_le : Real.log (1 + ε / wr) ≤ ε / wr := by
    have : (0 : ℝ) < 1 + ε / wr := by
      have : 0 ≤ ε / wr := div_nonneg hε hwr.le
      linarith
    have := Real.log_le_sub_one_of_pos this
    linarith
  have hlow'' : (2 + (M : ℝ)) ^ (-C) ≤ ε / wr := by
    have : (2 + (M : ℝ)) ^ (-C) ≤ |(m : ℝ) * L₁ - (f : ℝ) * L₂| := hlow'
    rw [habs] at this
    linarith
  have h3 : ((2 + K) * (2 + Real.log wr)) ^ (-C) ≤ (2 + (M : ℝ)) ^ (-C) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hM_bound (by linarith)
  have h4 : (2 + K) ^ (-C) * (2 + Real.log wr) ^ (-C) =
      ((2 + K) * (2 + Real.log wr)) ^ (-C) := by
    have : 0 ≤ 2 + Real.log wr := by linarith
    exact (Real.mul_rpow (by linarith) this).symm
  have h5 : (2 + K) ^ (-C) * (2 + Real.log wr) ^ (-C) ≤ ε / wr := by
    rw [h4]; exact le_trans h3 hlow''
  have h6 : (2 + K) ^ (-C) * wr * (2 + Real.log wr) ^ (-C) ≤ ε := by
    have := mul_le_mul_of_nonneg_right h5 hwr.le
    have : ε / wr * wr = ε := div_mul_cancel₀ ε (ne_of_gt hwr)
    linarith
  exact h6

/-! ## From a gap between two bases to the overshoot of a row -/

/-- Given a gap estimate for the pair `(b, b')` with slack `e`, the row with
base `d = b ^ e` overshoots `w = b' ^ f` by at least
`c · w · (2 + log w)^(−C)`. -/
theorem overshoot_of_gap {b b' d w e f : ℕ} {c C : ℝ}
    (hw2 : 2 ≤ w)
    (hde : d = b ^ e) (hd : 1 < d) (hwf : w = b' ^ f) (hf : 1 ≤ f)
    (hgap : ∀ f' m' : ℕ, 1 ≤ f' → e ≤ m' → b ^ (m' - e) < b' ^ f' → b' ^ f' ≤ b ^ m' →
      c * ((b' ^ f' : ℕ) : ℝ) * (2 + Real.log ((b' ^ f' : ℕ) : ℝ)) ^ (-C) ≤
        ((b ^ m' : ℕ) : ℝ) - ((b' ^ f' : ℕ) : ℝ)) :
    c * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) ≤ (nextPow d w : ℝ) - (w : ℝ) := by
  set m : ℕ := Nat.clog d w
  have hm1 : 1 ≤ m := Nat.clog_pos hd (by omega)
  have hwle : w ≤ d ^ m := le_nextPow hd
  have hlt : d ^ (m - 1) < w :=
    (Nat.lt_clog_iff_pow_lt hd).mp (by omega : m - 1 < m)
  set m' : ℕ := e * m
  have hme : e ≤ m' := by
    have : e * 1 ≤ e * m := Nat.mul_le_mul_left e hm1
    simpa [m'] using this
  have hmeq : m' - e = e * (m - 1) := by
    dsimp [m']
    have h1 : e * (m - 1) = e * m - e := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hblt : b ^ (m' - e) < b' ^ f := by
    rw [hmeq, ← hwf]
    calc b ^ (e * (m - 1)) = d ^ (m - 1) := by rw [hde, pow_mul]
      _ < w := hlt
  have hble : b' ^ f ≤ b ^ m' := by
    rw [← hwf]
    calc w ≤ d ^ m := hwle
      _ = b ^ (e * m) := by rw [hde, pow_mul]
      _ = b ^ m' := rfl
  have hg := hgap f m' hf hme hblt hble
  have hnp : nextPow d w = b ^ m' := by
    unfold nextPow
    change d ^ m = b ^ m'
    rw [hde, pow_mul]
  rw [hnp, hwf]
  exact hg


/-! ## Two distinct primitive bases from `gcd D = 1` -/

/-- If `D` is nonempty, consists of integers `≥ 3` and has gcd `1`, then `D`
contains two elements with distinct primitive roots. -/
theorem exists_pair_primitive_ne {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hgcd : D.gcd id = 1) :
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, ∃ b₁ e₁ b₂ e₂ : ℕ,
      IsPrim b₁ ∧ IsPrim b₂ ∧ b₁ ≠ b₂ ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ d₁ = b₁ ^ e₁ ∧ d₂ = b₂ ^ e₂ := by
  by_contra h
  obtain ⟨d₀, hd₀⟩ := hDne
  have hd₀2 : 2 ≤ d₀ := by have := hD d₀ hd₀; omega
  obtain ⟨b₀, e₀, hb₀, he₀, hd₀_eq⟩ := exists_prim_root hd₀2
  have hkey : ∀ d ∈ D, ∀ b e : ℕ, IsPrim b → 1 ≤ e → d = b ^ e → b = b₀ := by
    intro d hd b e hb he hde
    by_contra hne
    exact h ⟨d₀, hd₀, d, hd, b₀, e₀, b, e, hb₀, hb, fun h' ↦ hne h'.symm, he₀, he, hd₀_eq, hde⟩
  have hdvd : ∀ d ∈ D, b₀ ∣ d := by
    intro d hd
    have hd2 : 2 ≤ d := by have := hD d hd; omega
    obtain ⟨b, e, hb, he, hde⟩ := exists_prim_root hd2
    have hbe : b = b₀ := hkey d hd b e hb he hde
    rw [hde, hbe]
    exact ⟨b₀ ^ (e - 1), by
      calc b₀ ^ e = b₀ ^ (e - 1 + 1) := by rw [Nat.sub_add_cancel he]
        _ = b₀ ^ (e - 1) * b₀ := pow_succ b₀ (e - 1)
        _ = b₀ * b₀ ^ (e - 1) := mul_comm _ _⟩
  have h1 : b₀ ∣ D.gcd id := Finset.dvd_gcd hdvd
  rw [hgcd] at h1
  have hb0 : 2 ≤ b₀ := hb₀.1
  have h2 : b₀ ≤ 1 := Nat.le_of_dvd (by omega) h1
  omega

/-- **The overshoot theorem.**  Assuming `TwoLogOn S C` for a set `S` containing
the primitive roots of the elements of `D`, every power `w = d₀ ^ j` (`d₀ ∈ D`,
`j ≥ 1`, `w ≥ 2`) is overshot by some row `d₁ ∈ D`:
`nextPow d₁ w − w ≥ c · w · (2 + log w)^(−C)`, with `c > 0` independent of `w`,
`d₀` and `j`. -/
theorem overshoot_of_two_log {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hgcd : D.gcd id = 1) {S : Finset ℕ}
    (hS : ∀ d ∈ D, ∀ b e : ℕ, IsPrim b → 1 ≤ e → d = b ^ e → b ∈ S)
    {C : ℝ} (hC : 0 < C) (hunif : TwoLogOn S C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (w d₀ j : ℕ), 2 ≤ w → d₀ ∈ D → 1 ≤ j → w = d₀ ^ j →
        ∃ d₁ ∈ D, c * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) ≤
          (nextPow d₁ w : ℝ) - (w : ℝ) := by
  have hD1 : ∀ d ∈ D, 1 < d := fun d hd ↦ by have := hD d hd; omega
  set dmax : ℕ := D.sup id
  have hdmax_ge : ∀ d ∈ D, d ≤ dmax := fun d hd ↦ Finset.le_sup (f := id) hd
  obtain ⟨c, hc, hgap⟩ := gap_of_two_log hC hunif dmax
  obtain ⟨d₁, hd₁, d₂, hd₂, b₁, e₁, b₂, e₂, hb₁, hb₂, hne, he₁, he₂, hde₁, hde₂⟩ :=
    exists_pair_primitive_ne hD hDne hgcd
  have hb₁S : b₁ ∈ S := hS d₁ hd₁ b₁ e₁ hb₁ he₁ hde₁
  have hb₂S : b₂ ∈ S := hS d₂ hd₂ b₂ e₂ hb₂ he₂ hde₂
  have he₁max : e₁ ≤ dmax := by
    have h1 : e₁ < b₁ ^ e₁ := Nat.lt_pow_self hb₁.1
    have h2 : b₁ ^ e₁ ≤ dmax := by rw [← hde₁]; exact hdmax_ge d₁ hd₁
    omega
  have he₂max : e₂ ≤ dmax := by
    have h1 : e₂ < b₂ ^ e₂ := Nat.lt_pow_self hb₂.1
    have h2 : b₂ ^ e₂ ≤ dmax := by rw [← hde₂]; exact hdmax_ge d₂ hd₂
    omega
  refine ⟨c, hc, ?_⟩
  intro w d₀ j hw2 hd₀ hj hw
  have hd₀2 : 2 ≤ d₀ := by have := hD d₀ hd₀; omega
  obtain ⟨b₀, e₀, hb₀, he₀, hd₀_eq⟩ := exists_prim_root hd₀2
  have hb₀S : b₀ ∈ S := hS d₀ hd₀ b₀ e₀ hb₀ he₀ hd₀_eq
  set f : ℕ := e₀ * j
  have hf : 1 ≤ f := by
    have : 0 < e₀ * j := Nat.mul_pos (by omega) (by omega)
    omega
  have hwf : w = b₀ ^ f := by rw [hw, hd₀_eq, ← pow_mul]
  by_cases hcase : b₁ ≠ b₀
  · refine ⟨d₁, hd₁, ?_⟩
    exact overshoot_of_gap hw2 hde₁ (hD1 d₁ hd₁) hwf hf
      (hgap b₁ b₀ e₁ hb₁S hb₀S hb₁ hb₀ hcase he₁ he₁max)
  · refine ⟨d₂, hd₂, ?_⟩
    have hbeq : b₁ = b₀ := not_ne_iff.mp hcase
    have hwf' : w = b₁ ^ f := by rw [hwf, hbeq]
    exact overshoot_of_gap hw2 hde₂ (hD1 d₂ hd₂) hwf' hf
      (hgap b₂ b₁ e₂ hb₂S hb₁S hb₂ hb₁ hne.symm he₂ he₂max)

/-! ## The surplus hypothesis -/

/-- The surplus hypothesis, assuming the overshoot estimate.  This covers the
hard case `σ(D) = 1`. -/
theorem hsurplus_of_overshoot {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (k : ℕ)
    (hov : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (w d₀ j : ℕ), 2 ≤ w → d₀ ∈ D → 1 ≤ j → w = d₀ ^ j →
        ∃ d₁ ∈ D, c * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) ≤
          (nextPow d₁ w : ℝ) - (w : ℝ)) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 1 ≤ 2 * δ * (2 : ℝ) ^ N ∧
      ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1), 2 ^ N ≤ labelWeight p →
        8 * δ * (2 : ℝ) ^ N ≤
          (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1 := by
  obtain ⟨c, C, hc, hC, hover⟩ := hov
  have hD1 : ∀ d ∈ D, 1 < d := fun d hd ↦ by have := hD d hd; omega
  set dmax : ℕ := D.sup id
  have hdmax_ge : ∀ d ∈ D, d ≤ dmax := fun d hd ↦ Finset.le_sup (f := id) hd
  obtain ⟨d₀', hd₀'⟩ := hDne
  have hdmax3 : 3 ≤ dmax := le_trans (hD d₀' hd₀') (hdmax_ge d₀' hd₀')
  have hdmax1 : (0 : ℝ) < (dmax : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hdmax3
    linarith
  set c' : ℝ := c / ((dmax : ℝ) - 1)
  have hc' : 0 < c' := by positivity
  set L₀ : ℝ := ∑ d ∈ D, (d : ℝ) ^ k / ((d : ℝ) - 1)
  obtain ⟨W₀, hW₀⟩ := exists_pow_log_le_rpow hC
  set B : ℝ := max (max W₀ ((L₀ + 3) / c')) 4
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop B))
  have hmB : B ≤ (2 : ℝ) ^ m := hm m le_rfl
  set N : ℕ := 2 * m
  have hBN : B ≤ (2 : ℝ) ^ N :=
    le_trans hmB (pow_le_pow_right₀ (by norm_num) (by dsimp [N]; omega))
  have h2N2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    have h4 : (4 : ℝ) ≤ B := le_max_right _ _
    linarith
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  refine ⟨1 / (2 * (2 : ℝ) ^ N), N, by positivity, ?_, ?_⟩
  · have hhalf' : (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 / 2 := by
      have hNne : (2 : ℝ) ^ N ≠ 0 := hNpos.ne'
      field_simp
    have hδ1 : 2 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 := by
      calc 2 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N
          = 2 * ((1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N) := by ring
        _ = 2 * (1 / 2) := by rw [hhalf']
        _ = 1 := by norm_num
    linarith
  · intro M hM p hp hwp
    have hp' := mem_labelsBelow hp
    set w : ℕ := labelWeight p
    have hwM : w ≤ M + 1 := le_of_lt hp'.2.2
    have hd₀ : p.1 ∈ D := hp'.1
    have hw_ge : (2 : ℝ) ^ N ≤ (w : ℝ) := by exact_mod_cast hwp
    have hw2 : 2 ≤ w := by
      have : (2 : ℝ) ≤ (w : ℝ) := le_trans h2N2 hw_ge
      exact_mod_cast this
    have hj : 1 ≤ p.2 := by
      by_contra h0
      have hz : p.2 = 0 := by omega
      have hw1 : w = 1 := by simp [w, labelWeight, hz]
      omega
    obtain ⟨d₁, hd₁, hov'⟩ := hover w p.1 p.2 hw2 hd₀ hj rfl
    have hcap := prefixCapacity_ge_surplus hD1 k M w hwM
    have hσR : (1 : ℝ) ≤ ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ := by
      have : ((1 : ℚ) : ℝ) ≤ ((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast hσ
      push_cast at this
      simpa using this
    have hterm : ((nextPow d₁ w : ℝ) - (w : ℝ)) / ((d₁ : ℝ) - 1) ≤
        ∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1) := by
      refine Finset.single_le_sum
        (f := fun d ↦ ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) (fun d hd ↦ ?_) hd₁
      have hle : (w : ℝ) ≤ (nextPow d w : ℝ) := by exact_mod_cast le_nextPow (hD1 d hd)
      have hpos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
        linarith
      exact div_nonneg (by linarith) hpos.le
    have hd₁pos : (0 : ℝ) < (d₁ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hD d₁ hd₁
      linarith
    have hd₁max : (d₁ : ℝ) - 1 ≤ (dmax : ℝ) - 1 := by
      have : (d₁ : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hdmax_ge d₁ hd₁
      linarith
    have hnn : 0 ≤ (nextPow d₁ w : ℝ) - (w : ℝ) := by
      have : (w : ℝ) ≤ (nextPow d₁ w : ℝ) := by exact_mod_cast le_nextPow (hD1 d₁ hd₁)
      linarith
    have hsur : c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) ≤
        ∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1) := by
      have h1 : c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) =
          (c * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C)) / ((dmax : ℝ) - 1) := by
        dsimp [c']; ring
      rw [h1]
      have h2 : (c * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C)) / ((dmax : ℝ) - 1) ≤
          ((nextPow d₁ w : ℝ) - (w : ℝ)) / ((dmax : ℝ) - 1) :=
        div_le_div_of_nonneg_right hov' hdmax1.le
      have h3 : ((nextPow d₁ w : ℝ) - (w : ℝ)) / ((dmax : ℝ) - 1) ≤
          ((nextPow d₁ w : ℝ) - (w : ℝ)) / ((d₁ : ℝ) - 1) :=
        div_le_div_of_nonneg_left hnn hd₁pos hd₁max
      exact le_trans (le_trans h2 h3) hterm
    have hmul : (w : ℝ) ≤ (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) := by
      have : (w : ℝ) * 1 ≤ (w : ℝ) * ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hσR (by positivity)
      linarith
    have hcap2 : c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) + (w : ℝ) - L₀ ≤
        (Transfer.prefixCapacity D k M w : ℝ) := by
      calc c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) + (w : ℝ) - L₀
          ≤ (∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) + (w : ℝ) - L₀ := by
              linarith [hsur]
        _ ≤ (∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) +
              (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) - L₀ := by linarith [hmul]
        _ ≤ (Transfer.prefixCapacity D k M w : ℝ) := hcap
    have hwW₀ : W₀ ≤ (w : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hBN hw_ge)
    have hplog : (2 + Real.log (w : ℝ)) ^ C ≤ (w : ℝ) ^ (1 / 2 : ℝ) := hW₀ (w : ℝ) hwW₀
    have hXpos : 0 < 2 + Real.log (w : ℝ) := by
      have : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
      linarith
    have hinv : ((w : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (2 + Real.log (w : ℝ)) ^ (-C) := by
      rw [Real.rpow_neg hXpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hXpos C) hplog
    have hwnn : 0 ≤ (w : ℝ) := by positivity
    have hhalf : (w : ℝ) * ((w : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (w : ℝ) ^ (1 / 2 : ℝ) := by
      have hwp : 0 < (w : ℝ) := by positivity
      calc (w : ℝ) * ((w : ℝ) ^ (1 / 2 : ℝ))⁻¹
          = (w : ℝ) ^ (1 : ℝ) * ((w : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.rpow_one]
        _ = (w : ℝ) ^ (1 : ℝ) * (w : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_neg hwp.le]
        _ = (w : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := (Real.rpow_add hwp _ _).symm
        _ = (w : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have hgrow : c' * (w : ℝ) ^ (1 / 2 : ℝ) ≤
        c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) := by
      have h1 : (w : ℝ) ^ (1 / 2 : ℝ) ≤ (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) := by
        rw [← hhalf]
        exact mul_le_mul_of_nonneg_left hinv hwnn
      calc c' * (w : ℝ) ^ (1 / 2 : ℝ)
          ≤ c' * ((w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C)) :=
            mul_le_mul_of_nonneg_left h1 hc'.le
        _ = c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) := by ring
    have hwrpow : ((2 : ℝ) ^ N) ^ (1 / 2 : ℝ) ≤ (w : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hw_ge (by norm_num)
    have hNhalf : ((2 : ℝ) ^ N) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by positivity)]
      have hexp : (N : ℝ) * (1 / 2 : ℝ) = (m : ℝ) := by dsimp [N]; push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hB2 : (L₀ + 3) / c' ≤ (2 : ℝ) ^ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmB
    have hfin : L₀ + 3 ≤ c' * (w : ℝ) ^ (1 / 2 : ℝ) := by
      have h3 : L₀ + 3 ≤ c' * (2 : ℝ) ^ m := by
        have := mul_le_mul_of_nonneg_left hB2 hc'.le
        have : c' * ((L₀ + 3) / c') = L₀ + 3 := by
          have := hc'.ne'
          field_simp
        linarith
      have h4 : c' * (2 : ℝ) ^ m ≤ c' * (w : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hNhalf]
        exact mul_le_mul_of_nonneg_left hwrpow hc'.le
      linarith
    have hbig : L₀ + 3 ≤ c' * (w : ℝ) * (2 + Real.log (w : ℝ)) ^ (-C) :=
      le_trans hfin hgrow
    have hhalf'' : (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 / 2 := by
      have hNne : (2 : ℝ) ^ N ≠ 0 := hNpos.ne'
      field_simp
    have hδ2 : 8 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 4 := by
      calc 8 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N
          = 8 * ((1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N) := by ring
        _ = 8 * (1 / 2) := by rw [hhalf'']
        _ = 4 := by norm_num
    have hfin' : 4 ≤ (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) -
        (labelWeight p : ℝ) + 1 := by linarith [hcap2, hbig]
    linarith

/-- The surplus hypothesis in the easy case `σ(D) > 1`.  No logarithmic-form
input is needed here: the term `w (σ − 1)` alone is unbounded. -/
theorem hsurplus_of_sigma_gt_one {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (k : ℕ) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 1 ≤ 2 * δ * (2 : ℝ) ^ N ∧
      ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1), 2 ^ N ≤ labelWeight p →
        8 * δ * (2 : ℝ) ^ N ≤
          (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1 := by
  have hD1 : ∀ d ∈ D, 1 < d := fun d hd ↦ by have := hD d hd; omega
  set L₀ : ℝ := ∑ d ∈ D, (d : ℝ) ^ k / ((d : ℝ) - 1)
  set ε : ℝ := (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) - 1
  have hε : 0 < ε := by
    have : (1 : ℝ) < ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ := by
      have : ((1 : ℚ) : ℝ) < ((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast hσ
      push_cast at this
      simpa using this
    dsimp [ε]; linarith
  set B : ℝ := max ((L₀ + 3) / ε) 4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop B))
  have hBN : B ≤ (2 : ℝ) ^ N := hN N le_rfl
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  refine ⟨1 / (2 * (2 : ℝ) ^ N), N, by positivity, ?_, ?_⟩
  · have hhalf' : (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 / 2 := by
      have hNne : (2 : ℝ) ^ N ≠ 0 := hNpos.ne'
      field_simp
    have hδ1 : 2 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 := by
      calc 2 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N
          = 2 * ((1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N) := by ring
        _ = 2 * (1 / 2) := by rw [hhalf']
        _ = 1 := by norm_num
    linarith
  · intro M hM p hp hwp
    have hp' := mem_labelsBelow hp
    set w : ℕ := labelWeight p
    have hwM : w ≤ M + 1 := le_of_lt hp'.2.2
    have hw_ge : (2 : ℝ) ^ N ≤ (w : ℝ) := by exact_mod_cast hwp
    have hcap := prefixCapacity_ge_surplus hD1 k M w hwM
    have hsur0 : 0 ≤ ∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1) := by
      refine Finset.sum_nonneg fun d hd ↦ ?_
      have hle : (w : ℝ) ≤ (nextPow d w : ℝ) := by exact_mod_cast le_nextPow (hD1 d hd)
      have hpos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
        linarith
      exact div_nonneg (by linarith) hpos.le
    have hmul : (w : ℝ) * ε = (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) - (w : ℝ) := by
      dsimp [ε]; ring
    have hcap2 : (w : ℝ) * ε + (w : ℝ) - L₀ ≤ (Transfer.prefixCapacity D k M w : ℝ) := by
      calc (w : ℝ) * ε + (w : ℝ) - L₀
          ≤ (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) - L₀ := by linarith [hmul]
        _ ≤ (∑ d ∈ D, ((nextPow d w : ℝ) - (w : ℝ)) / ((d : ℝ) - 1)) +
              (w : ℝ) * (∑ d ∈ D, ((d : ℝ) - 1)⁻¹) - L₀ := by linarith [hsur0]
        _ ≤ (Transfer.prefixCapacity D k M w : ℝ) := hcap
    have hBN2 : (L₀ + 3) / ε ≤ (2 : ℝ) ^ N := le_trans (le_max_left _ _) hBN
    have hfin : L₀ + 3 ≤ (w : ℝ) * ε := by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hBN2 hw_ge) hε.le
      have h2 : (L₀ + 3) / ε * ε = L₀ + 3 := div_mul_cancel₀ _ hε.ne'
      linarith
    have hhalf'' : (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 1 / 2 := by
      have hNne : (2 : ℝ) ^ N ≠ 0 := hNpos.ne'
      field_simp
    have hδ2 : 8 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N = 4 := by
      calc 8 * (1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N
          = 8 * ((1 / (2 * (2 : ℝ) ^ N)) * (2 : ℝ) ^ N) := by ring
        _ = 8 * (1 / 2) := by rw [hhalf'']
        _ = 4 := by norm_num
    have hfin' : 4 ≤ (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) -
        (labelWeight p : ℝ) + 1 := by linarith [hcap2, hfin]
    linarith

/-- **The future-surplus hypothesis for every valid `D`.**

The only non-elementary input is the logarithmic-form bound `hunif` on the
finite set `S` of primitive roots, which is the first conclusion of
`Erdos124.External.two_log_lower_bound` (Matveev's theorem for two
multiplicatively independent integers).  `Erdos124/Paper/Sec27_Matveev.lean`
discharges it and removes the hypothesis. -/
theorem hsurplus_of_two_log {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hgcd : D.gcd id = 1) (k : ℕ)
    {S : Finset ℕ} (hS : ∀ d ∈ D, ∀ b e : ℕ, IsPrim b → 1 ≤ e → d = b ^ e → b ∈ S)
    {C : ℝ} (hC : 0 < C) (hunif : TwoLogOn S C) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 1 ≤ 2 * δ * (2 : ℝ) ^ N ∧
      ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1), 2 ^ N ≤ labelWeight p →
        8 * δ * (2 : ℝ) ^ N ≤
          (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1 := by
  by_cases hσ1 : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹
  · obtain ⟨c, hc, hov⟩ := overshoot_of_two_log hD hDne hgcd hS hC hunif
    exact hsurplus_of_overshoot hD hDne hσ k ⟨c, C, hc, hC, hov⟩
  · exact hsurplus_of_sigma_gt_one hD (lt_of_le_of_ne hσ hσ1) k

end Surplus
end Paper
end Erdos124
