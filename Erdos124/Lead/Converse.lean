/-
Adapted from arex1337/formal-conjectures-proofs, file Erdos124/Converse.lean
(commit 3b7d581c75fd00e482deabfb20675cf3ccfaf49f), licensed under Apache-2.0.
The source proof is reused with attribution; namespace and imports were adjusted
to this project's `Erdos124.Lead` development.
-/
-- Erdős problem #124 — Target 2: the Pomerance necessity converse.
-- Assembly: the counting bound (geometric sums) + the positioning lemma give
-- arbitrarily large unrepresentable integers whenever σ := ∑ 1/(d−1) < 1.
import Erdos124.Lead.Position
import Erdos124.Lead.Basic

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-- Counting bound: an element of `P(d, 0)` bounded by `n` uses only exponents
`≤ Nat.log d n`, hence is at most the geometric sum `(d^(e+1) − 1)/(d − 1)`. -/
theorem sumsOfDistinctPowers_le {d n : ℕ} (hd : 2 ≤ d) (hn : n ≠ 0)
    {a : ℕ} (ha : a ∈ sumsOfDistinctPowers d 0) (han : a ≤ n) :
    (a : ℝ) ≤ ((d : ℝ) ^ (Nat.log d n + 1) - 1) / ((d : ℝ) - 1) := by
  obtain ⟨s, -, rfl⟩ := ha
  have hsub : s ⊆ Finset.range (Nat.log d n + 1) := by
    intro i hi
    have h1 : d ^ i ≤ ∑ j ∈ s, d ^ j := Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
    have h2 : d ^ i ≤ n := le_trans h1 han
    have h3 : i ≤ Nat.log d n := (Nat.le_log_iff_pow_le (by omega) hn).mpr h2
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h3)
  have hle : (∑ i ∈ s, d ^ i : ℕ) ≤ ∑ i ∈ Finset.range (Nat.log d n + 1), d ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le _)
  have hcast : ((∑ i ∈ Finset.range (Nat.log d n + 1), d ^ i : ℕ) : ℝ)
      = ((d : ℝ) ^ (Nat.log d n + 1) - 1) / ((d : ℝ) - 1) := by
    push_cast
    exact geom_sum_eq (by exact_mod_cast (by omega : d ≠ 1)) _
  have h1 : ((∑ i ∈ s, d ^ i : ℕ) : ℝ)
      ≤ ((∑ i ∈ Finset.range (Nat.log d n + 1), d ^ i : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle
  rwa [hcast] at h1

/-- From the position statement to the power bound: if the fractional part of
`log n / log d` is at least `1 − δ`, then `d^(Nat.log d n + 1) ≤ n * exp (log d * δ)`. -/
theorem pow_succ_log_le_of_fract_ge {d n : ℕ} (hd : 2 ≤ d) (hn : n ≠ 0)
    {δ : ℝ} (h : 1 - δ ≤ Int.fract (Real.log n / Real.log d)) :
    (d : ℝ) ^ (Nat.log d n + 1) ≤ n * Real.exp (Real.log d * δ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : (0 : ℝ) < Real.log d := Real.log_pos hd1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set e := Nat.log d n with he
  have hde : (d : ℝ) ^ e ≤ n := by
    have := Nat.pow_log_le_self d hn
    exact_mod_cast this
  have hele : (e : ℝ) ≤ Real.log n / Real.log d := by
    rw [le_div_iff₀ hlogd]
    have h2 : Real.log ((d : ℝ) ^ e) = (e : ℝ) * Real.log d := Real.log_pow _ _
    have h3 : Real.log ((d : ℝ) ^ e) ≤ Real.log n :=
      Real.log_le_log (by positivity) hde
    rw [h2] at h3
    exact h3
  have hK : (e : ℤ) ≤ ⌊Real.log n / Real.log d⌋ := by
    rw [Int.le_floor]
    exact_mod_cast hele
  have hK1 : ((⌊Real.log n / Real.log d⌋ : ℝ) + 1) * Real.log d ≤ Real.log n + Real.log d * δ := by
    have h1 : (⌊Real.log n / Real.log d⌋ : ℝ) + 1 ≤ Real.log n / Real.log d + δ := by
      have hfrac : Int.fract (Real.log n / Real.log d)
          = Real.log n / Real.log d - ⌊Real.log n / Real.log d⌋ := (Int.self_sub_floor _).symm
      rw [hfrac] at h
      linarith [h]
    have h2 := mul_le_mul_of_nonneg_right h1 hlogd.le
    have h3 : (Real.log n / Real.log d + δ) * Real.log d = Real.log n + δ * Real.log d := by
      rw [add_mul, div_mul_cancel₀ _ hlogd.ne']
    rw [h3] at h2
    have h5 : δ * Real.log d = Real.log d * δ := mul_comm _ _
    linarith [h2, h5]
  have hexp1 : (d : ℝ) ^ (e + 1) = Real.exp ((e + 1 : ℕ) * Real.log d) := by
    conv_lhs => rw [← Real.exp_log hdpos]
    exact (Real.exp_nat_mul _ _).symm
  have hK' : (e : ℝ) ≤ (⌊Real.log n / Real.log d⌋ : ℝ) := by exact_mod_cast hK
  have hstep : ((e : ℝ) + 1) * Real.log d ≤ Real.log n + Real.log d * δ := by
    have h1 : ((e : ℝ) + 1) * Real.log d ≤ ((⌊Real.log n / Real.log d⌋ : ℝ) + 1) * Real.log d :=
      mul_le_mul_of_nonneg_right (by linarith) hlogd.le
    exact le_trans h1 hK1
  calc (d : ℝ) ^ (e + 1) = Real.exp ((e + 1 : ℕ) * Real.log d) := hexp1
    _ ≤ Real.exp (Real.log n + Real.log d * δ) := by
        apply Real.exp_le_exp.mpr
        have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by norm_cast
        rw [hcast]
        exact hstep
    _ = n * Real.exp (Real.log d * δ) := by
        rw [Real.exp_add, Real.exp_log hnpos]

/-- **Pomerance's converse (Erdős #124, necessity direction).** Formalization of
Tao's reconstruction (forum, 01 Dec 2025): for finite `D` with all `d ≥ 3`, if all
sufficiently large `n` lie in the sumset `∑ d ∈ D, P(d, 0)`, then `∑ 1/(d−1) ≥ 1`.
Contrapositive is the strict interior `σ < 1`: positioning gives arbitrarily large
`n` just below the next power of every base, where the counting bound forces
`n ≤ n·E·σ < n`. No Baker-type input is needed in this direction. -/
theorem converse {D : Finset ℕ} (hD₃ : ∀ d ∈ D, 3 ≤ d)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0) :
    1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  by_contra hcon
  set σ : ℝ := ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ with hσdef
  have hσ : σ < 1 := by
    have h1 : (∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) < 1 := lt_of_not_ge hcon
    have h2 : (((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ)) : ℝ) < 1 := by exact_mod_cast h1
    have h3 : (((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ)) : ℝ) = σ := by
      rw [hσdef, Rat.cast_sum]
      exact Finset.sum_congr rfl
        (fun d _ => by rw [Rat.cast_inv, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one])
    rw [h3] at h2
    exact h2
  by_cases hD : D = ∅
  · subst hD
    rw [Finset.sum_empty] at h
    have hne : ∃ᶠ n in atTop, n ∉ (0 : Set ℕ) := by
      rw [frequently_atTop]
      intro a
      exact ⟨a + 1, Nat.le_succ a, by rw [Set.mem_zero]; omega⟩
    exact (not_eventually.mpr hne) h
  · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have hσpos : 0 < σ := by
      obtain ⟨d₀, hd₀⟩ := hDne
      have hterm : ∀ d ∈ D, 0 ≤ ((d : ℝ) - 1)⁻¹ := by
        intro d hd
        have h1d : (1 : ℝ) ≤ d := by
          have := hD₃ d hd
          exact_mod_cast (by omega : 1 ≤ d)
        exact inv_nonneg.mpr (sub_nonneg.mpr h1d)
      have h1 : ((d₀ : ℝ) - 1)⁻¹ ≤ σ := hσdef ▸ Finset.single_le_sum hterm hd₀
      have hpos : 0 < ((d₀ : ℝ) - 1)⁻¹ := by
        apply inv_pos.mpr
        have h2d : (2 : ℝ) ≤ d₀ := by
          have := hD₃ d₀ hd₀
          exact_mod_cast (by omega : 2 ≤ d₀)
        linarith
      exact lt_of_lt_of_le hpos h1
    set E : ℝ := (1 + σ) / (2 * σ) with hE
    have hE1 : 1 < E := by
      rw [hE, lt_div_iff₀ (by positivity : (0:ℝ) < 2 * σ)]
      linarith [hσ, hσpos]
    have hEσ : E * σ < 1 := by
      have h4 : (1 + σ) / (2 * σ) * σ = (1 + σ) / 2 := by
        field_simp [hσpos.ne']
      rw [hE, h4]
      linarith [hσ]
    have hlogE : 0 < Real.log E := Real.log_pos hE1
    have hfreq : ∃ᶠ n in atTop, n ∉ ∑ d ∈ D, sumsOfDistinctPowers d 0 := by
      rw [frequently_atTop]
      intro N₀
      have hβpos : ∀ d : ↥D, 0 < Real.log (d : ℝ) := by
        intro d
        have h3d := hD₃ d.1 d.2
        exact Real.log_pos (by exact_mod_cast (by omega : 1 < d.1))
      have hδpos : ∀ d : ↥D, 0 < min (Real.log E / Real.log (d : ℝ)) (1 / 2) := by
        intro d
        exact lt_min (div_pos hlogE (hβpos d)) one_half_pos
      obtain ⟨n, hTn, hposn⟩ := exists_nat_log_fract_ge _ hβpos _ hδpos
        (Real.log ((max N₀ 1 : ℕ) : ℝ))
      have hlogpos : 0 < Real.log n :=
        lt_of_le_of_lt (Real.log_natCast_nonneg _) hTn
      have hnn : n ≠ 0 := by
        rcases Nat.eq_zero_or_pos n with h0 | hp
        · subst h0
          simp [Real.log_zero] at hlogpos
        · exact Nat.pos_iff_ne_zero.mp hp
      have hnposR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnn)
      have hnN : N₀ ≤ n := by
        have h1 : ((max N₀ 1 : ℕ) : ℝ) < (n : ℝ) := by
          have h2 : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          exact (Real.log_lt_log_iff h2 hnposR).mp hTn
        have h3 : max N₀ 1 < n := by exact_mod_cast h1
        omega
      refine ⟨n, hnN, ?_⟩
      intro hmem
      obtain ⟨g, hg, hgsum⟩ := (Set.mem_finsetSum D (fun d => sumsOfDistinctPowers d 0) n).mp hmem
      have hgle : ∀ d ∈ D, g d ≤ n := by
        intro d hd
        rw [← hgsum]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le _) hd
      have hper : ∀ d ∈ D, (g d : ℝ) < (n : ℝ) * E / ((d : ℝ) - 1) := by
        intro d hd
        have hd2 : 2 ≤ d := by
          have := hD₃ d hd
          omega
        have hb1 := sumsOfDistinctPowers_le hd2 hnn (hg hd) (hgle d hd)
        have hpow := pow_succ_log_le_of_fract_ge hd2 hnn (hposn ⟨d, hd⟩)
        have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd2
          linarith
        have hexp : Real.exp (Real.log d * min (Real.log E / Real.log d) (1 / 2)) ≤ E := by
          have h1 : Real.log d * min (Real.log E / Real.log d) (1 / 2) ≤ Real.log E := by
            have hlogd : (0 : ℝ) < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
            have h2 : Real.log d * (Real.log E / Real.log d) = Real.log E := by
              rw [mul_comm, div_mul_cancel₀ _ hlogd.ne']
            have h3 : Real.log d * min (Real.log E / Real.log d) (1 / 2)
                ≤ Real.log d * (Real.log E / Real.log d) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hlogd.le
            rw [h2] at h3
            exact h3
          calc Real.exp (Real.log d * min (Real.log E / Real.log d) (1 / 2))
              ≤ Real.exp (Real.log E) := Real.exp_le_exp.mpr h1
            _ = E := Real.exp_log (lt_trans zero_lt_one hE1)
        calc (g d : ℝ) ≤ ((d : ℝ) ^ (Nat.log d n + 1) - 1) / ((d : ℝ) - 1) := hb1
          _ < ((d : ℝ) ^ (Nat.log d n + 1)) / ((d : ℝ) - 1) := by
              rw [div_lt_iff₀ hd1pos, div_mul_cancel₀ _ hd1pos.ne']
              exact sub_lt_self _ one_pos
          _ ≤ (n : ℝ) * E / ((d : ℝ) - 1) := by
              apply div_le_div_of_nonneg_right _ hd1pos.le
              exact le_trans hpow (mul_le_mul_of_nonneg_left hexp hnposR.le)
      have h1 : ((∑ d ∈ D, g d : ℕ) : ℝ) < ∑ d ∈ D, (n : ℝ) * E / ((d : ℝ) - 1) := by
        push_cast
        exact Finset.sum_lt_sum_of_nonempty hDne (fun d hd => hper d hd)
      rw [hgsum] at h1
      have h2 : ∑ d ∈ D, (n : ℝ) * E / ((d : ℝ) - 1) = (n : ℝ) * E * σ := by
        rw [hσdef, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d _ => by rw [div_eq_mul_inv])
      rw [h2] at h1
      have h4 : (n : ℝ) * E * σ < n := by
        rw [mul_assoc]
        calc (n : ℝ) * (E * σ) < n * 1 := mul_lt_mul_of_pos_left hEσ hnposR
          _ = n := mul_one _
      exact (lt_irrefl _) (lt_trans h1 h4)
    exact (not_eventually.mpr hfreq) h

end Erdos124.Lead
