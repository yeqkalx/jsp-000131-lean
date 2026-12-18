import Erdos124.Defs
import Erdos124.Zero

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# Necessity of `σ ≥ 1`

If every sufficiently large integer is a sum of distinct powers of the bases in `D` (with no
cutoff), then `σ = ∑_{d ∈ D} 1/(d−1) ≥ 1`.  This is Pomerance's argument:

* pick `ε > 0` with `e^{2ε} σ < 1`;
* by simultaneous Diophantine approximation (`exists_approx`, a pigeonhole argument on the torus)
  there are arbitrarily large `t` and exponents `j d` with `|j d · log d − t| < ε` for all `d ∈ D`;
* hence the numbers `d ^ (j d)` all lie in `[e^{t−ε}, e^{t+ε}]`, so with `Y = min_d d ^ (j d)` the
  rows below `Y` have total weight at most `e^{2ε} Y σ < Y` (`le_of_mem_of_lt_inf`);
* therefore no integer in `(e^{2ε} Y σ, Y)` is representable, and this gap is arbitrarily long.

No cutoff hypothesis is needed: this is the `k = 0` converse of Erdős 124.
-/

/-- Two numbers of `[0,1)` that fall into the same one of the `Q` boxes of width `1/Q` differ by
less than `1/Q`. -/
theorem abs_sub_lt_of_natFloor_eq {Q : ℕ} (hQ : 0 < Q) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : ⌊(Q : ℝ) * a⌋₊ = ⌊(Q : ℝ) * b⌋₊) : |a - b| < 1 / (Q : ℝ) := by
  have hqa : 0 ≤ (Q : ℝ) * a := mul_nonneg (Nat.cast_nonneg Q) ha0
  have hqb : 0 ≤ (Q : ℝ) * b := mul_nonneg (Nat.cast_nonneg Q) hb0
  have h1 : (⌊(Q : ℝ) * a⌋₊ : ℝ) ≤ (Q : ℝ) * a := Nat.floor_le hqa
  have h2 : (Q : ℝ) * a < (⌊(Q : ℝ) * a⌋₊ : ℝ) + 1 := by
    simpa using Nat.lt_floor_add_one ((Q : ℝ) * a)
  have h3 : (⌊(Q : ℝ) * b⌋₊ : ℝ) ≤ (Q : ℝ) * b := Nat.floor_le hqb
  have h4 : (Q : ℝ) * b < (⌊(Q : ℝ) * b⌋₊ : ℝ) + 1 := by
    simpa using Nat.lt_floor_add_one ((Q : ℝ) * b)
  have hab : (Q : ℝ) * (a - b) < 1 := by
    have h5 : (Q : ℝ) * a < (⌊(Q : ℝ) * b⌋₊ : ℝ) + 1 := by rw [← h]; exact h2
    linarith
  have hba : (Q : ℝ) * (b - a) < 1 := by
    have h5 : (Q : ℝ) * b < (⌊(Q : ℝ) * a⌋₊ : ℝ) + 1 := by rw [h]; exact h4
    linarith
  have hq : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rw [← neg_div, div_lt_iff₀ hq]
    have e1 : (a - b) * (Q : ℝ) = (Q : ℝ) * (a - b) := by ring
    have e2 : (b - a) * (Q : ℝ) = (Q : ℝ) * (b - a) := by ring
    linarith
  · rw [lt_div_iff₀ hq]
    have e1 : (a - b) * (Q : ℝ) = (Q : ℝ) * (a - b) := by ring
    linarith

/-! ### Simultaneous approximation -/

/-- Simultaneous Diophantine approximation in the multiplicative form needed here: for every
`ε > 0` and every `M` there are `t ≥ M` and exponents `j d` such that `|j d · log d − t| < ε`
for all `d ∈ D`.

The proof is the pigeonhole argument on the torus: the points
`(fract(nM'/log d))_{d ∈ D}` for `n ≤ Q ^ #D` fall into `Q ^ #D` boxes, so two of them agree, and
the difference of the indices gives the required `t`.  Multiplying the family by `M'` is what makes
`t` arbitrarily large. -/
theorem exists_approx {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ (t : ℝ) (j : ℕ → ℕ), M ≤ t ∧ ∀ d ∈ D, |(j d : ℝ) * Real.log d - t| < ε := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · exact ⟨M, fun _ ↦ 0, le_rfl, by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ d ∈ D, Real.log (d : ℝ) ≤ B :=
    ⟨∑ d ∈ D, Real.log (d : ℝ), fun d hd ↦
      Finset.single_le_sum (f := fun x : ℕ ↦ Real.log (x : ℝ)) (fun x hx ↦
        Real.log_nonneg (by
          have h1 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hD x hx
          linarith)) hd⟩
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max (2 : ℝ) (B / ε))
  have hQ2 : 2 < Q := by
    have h1 : (2 : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ
    exact_mod_cast h1
  have hQε : ∀ d ∈ D, Real.log d / (Q : ℝ) < ε := by
    intro d hd
    have h1 : B / ε < (Q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ
    have h2 : Real.log d / ε ≤ B / ε := div_le_div_of_nonneg_right (hB d hd) hε.le
    have h3 : Real.log d / ε < (Q : ℝ) := h2.trans_lt h1
    rw [div_lt_iff₀ hε] at h3
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set M' : ℝ := max (max M 0) (B + 1)
  have hM'M : M ≤ M' := le_trans (le_max_left M 0) (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_trans (le_max_right M 0) (le_max_left _ _)
  have hM'B : B + 1 ≤ M' := le_max_right _ _
  set N : ℕ := Q ^ D.card + 1
  let f : Fin N → (↥D → Fin Q) := fun n d ↦
    ⟨⌊(Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ))⌋₊, by
      have hpos : 0 ≤ (Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ)) :=
        mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _)
      have hlt : (Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ)) < (Q : ℝ) := by
        have h1 : Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ)) < 1 := Int.fract_lt_one _
        have h2 : (Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ)) < (Q : ℝ) * 1 :=
          mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr (by omega))
        linarith
      have hle : ⌊(Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ))⌋₊ ≤
          (Q : ℝ) * Int.fract (((n : ℕ) : ℝ) * M' / Real.log (d : ℕ)) := Nat.floor_le hpos
      exact_mod_cast hle.trans_lt hlt⟩
  have hcard : Fintype.card (↥D → Fin Q) < Fintype.card (Fin N) := by
    have h1 : Fintype.card (↥D → Fin Q) = Q ^ D.card := by
      rw [Fintype.card_pi]
      simp [Finset.prod_const, Fintype.card_coe]
    rw [h1, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨n₁, n₂, hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨a, b, hab, hfab⟩ : ∃ a b : Fin N, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨n₁, n₂, h, hf⟩
    · exact ⟨n₂, n₁, h, hf.symm⟩
  set m : ℕ := (b : ℕ) - (a : ℕ)
  have hm1 : 1 ≤ m := by
    have : (a : ℕ) < (b : ℕ) := hab
    omega
  set A : ℝ := ((a : ℕ) : ℝ)
  set B' : ℝ := ((b : ℕ) : ℝ)
  have hBA : B' - A = (m : ℝ) := by
    have hle : (a : ℕ) ≤ (b : ℕ) := hab.le
    exact (Nat.cast_sub hle).symm
  refine ⟨(m : ℝ) * M',
    fun d ↦ (⌊B' * M' / Real.log (d : ℝ)⌋ - ⌊A * M' / Real.log (d : ℝ)⌋).toNat, ?_, ?_⟩
  · have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    calc M ≤ M' := hM'M
      _ = 1 * M' := (one_mul _).symm
      _ ≤ (m : ℝ) * M' := mul_le_mul_of_nonneg_right hm1' hM'0
  · intro d hd
    have hdlog : 0 < Real.log (d : ℝ) :=
      Real.log_pos (by have := hD d hd; exact_mod_cast (by omega))
    set x₁ : ℝ := A * M' / Real.log (d : ℝ)
    set x₂ : ℝ := B' * M' / Real.log (d : ℝ)
    have hfeq : f a ⟨d, hd⟩ = f b ⟨d, hd⟩ := congr_fun hfab ⟨d, hd⟩
    have hbox : ⌊(Q : ℝ) * Int.fract x₁⌋₊ = ⌊(Q : ℝ) * Int.fract x₂⌋₊ :=
      congr_arg Fin.val hfeq
    have hδ : |Int.fract x₂ - Int.fract x₁| < 1 / (Q : ℝ) :=
      abs_sub_lt_of_natFloor_eq (by omega) (Int.fract_nonneg _) (Int.fract_lt_one _)
        (Int.fract_nonneg _) (Int.fract_lt_one _) hbox.symm
    set J : ℤ := ⌊x₂⌋ - ⌊x₁⌋
    set δ : ℝ := Int.fract x₂ - Int.fract x₁
    have hx : x₂ - x₁ = (m : ℝ) * M' / Real.log (d : ℝ) := by
      have : x₂ - x₁ = (B' - A) * M' / Real.log (d : ℝ) := by
        simp only [x₁, x₂]; ring
      rw [this, hBA]
    have hsplit : x₂ - x₁ = (J : ℝ) + δ := by
      have h1 : x₂ = (⌊x₂⌋ : ℝ) + Int.fract x₂ := (Int.floor_add_fract x₂).symm
      have h2 : x₁ = (⌊x₁⌋ : ℝ) + Int.fract x₁ := (Int.floor_add_fract x₁).symm
      simp only [J, δ]
      push_cast
      linarith
    have hmul : ((m : ℝ) * M' / Real.log (d : ℝ)) * Real.log (d : ℝ) =
        ((J : ℝ) + δ) * Real.log (d : ℝ) :=
      congr_arg (· * Real.log (d : ℝ)) (hx.symm.trans hsplit)
    have hdiv : ((m : ℝ) * M' / Real.log (d : ℝ)) * Real.log (d : ℝ) = (m : ℝ) * M' :=
      div_mul_cancel₀ _ (ne_of_gt hdlog)
    have hexp : ((J : ℝ) + δ) * Real.log (d : ℝ) =
        (J : ℝ) * Real.log (d : ℝ) + δ * Real.log (d : ℝ) := by ring
    have hJeq : (J : ℝ) * Real.log (d : ℝ) = (m : ℝ) * M' - δ * Real.log (d : ℝ) := by linarith
    have hJ0 : 0 ≤ J := by
      have h1 : 1 ≤ (m : ℝ) * M' / Real.log (d : ℝ) := by
        rw [one_le_div hdlog]
        have hM'd : Real.log (d : ℝ) ≤ M' := le_trans (hB d hd) (le_trans (by linarith) hM'B)
        have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        calc Real.log (d : ℝ) ≤ M' := hM'd
          _ = 1 * M' := (one_mul _).symm
          _ ≤ (m : ℝ) * M' := mul_le_mul_of_nonneg_right hm1' hM'0
      have h2 : (1 : ℝ) / (Q : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hQ2.le)
      have h3 := abs_lt.mp hδ
      have hJdef : (J : ℝ) = (m : ℝ) * M' / Real.log (d : ℝ) - δ := by linarith
      have : (0 : ℝ) ≤ (J : ℝ) := by linarith
      exact_mod_cast this
    have hjd : (((J.toNat : ℕ) : ℝ)) = (J : ℝ) := by
      have h1 : ((J.toNat : ℕ) : ℤ) = J := Int.toNat_of_nonneg hJ0
      exact_mod_cast h1
    rw [hjd, hJeq]
    have hsub : (m : ℝ) * M' - δ * Real.log (d : ℝ) - (m : ℝ) * M' =
        -(δ * Real.log (d : ℝ)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos hdlog]
    calc |δ| * Real.log (d : ℝ) < (1 / (Q : ℝ)) * Real.log (d : ℝ) :=
          mul_lt_mul_of_pos_right hδ hdlog
      _ = Real.log (d : ℝ) / (Q : ℝ) := by ring
      _ < ε := hQε d hd

/-! ### The gap -/

/-- A sum of distinct powers of `d` that is smaller than `d ^ J` is at most
`(d ^ J − 1)/(d − 1)`. -/
theorem le_div_of_mem_sumsOfDistinctPowers {d J x : ℕ} (hd : 2 ≤ d)
    (hx : x ∈ sumsOfDistinctPowers d 0) (h : x < d ^ J) :
    (x : ℝ) ≤ (d : ℝ) ^ J / ((d : ℝ) - 1) := by
  rcases hx with ⟨s, _, rfl⟩
  have hsub : s ⊆ Finset.range J := by
    intro i hi
    rw [Finset.mem_range]
    have hi' : d ^ i ≤ ∑ i ∈ s, d ^ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hlt : d ^ i < d ^ J := lt_of_le_of_lt hi' h
    by_contra hge
    have hle : d ^ J ≤ d ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
    omega
  have hle : ∑ i ∈ s, d ^ i ≤ ∑ i ∈ Finset.range J, d ^ i := Finset.sum_le_sum_of_subset hsub
  have hid := mul_sum_range_pow d J (by omega)
  have hcast : ((d : ℝ) - 1) * (∑ i ∈ Finset.range J, (d ^ i : ℝ)) + 1 = (d : ℝ) ^ J := by
    have h1 : (((d - 1) * ∑ i ∈ Finset.range J, d ^ i + 1 : ℕ) : ℝ) = ((d ^ J : ℕ) : ℝ) := by
      rw [hid]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sum] at h1
    simp only [Nat.cast_pow] at h1
    exact h1
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hS : ((∑ i ∈ s, d ^ i : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range J, (d ^ i : ℝ) := by
    rw [Nat.cast_sum]
    exact_mod_cast hle
  rw [le_div_iff₀ (by linarith)]
  calc ((∑ i ∈ s, d ^ i : ℕ) : ℝ) * ((d : ℝ) - 1)
      ≤ (∑ i ∈ Finset.range J, (d ^ i : ℝ)) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hS (by linarith)
    _ ≤ (d : ℝ) ^ J := by linarith

/-- If the powers `d ^ (j d)` are all at most `c · Y`, where `Y` is their minimum, then every
representable integer below `Y` is at most `c · Y · σ`. -/
theorem le_of_mem_of_lt_inf {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (j : ℕ → ℕ) {c : ℝ} {n : ℕ}
    (hn : n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0)
    (hY : n < D.inf' hDne (fun d ↦ d ^ (j d)))
    (hrow : ∀ d ∈ D, (d : ℝ) ^ (j d) ≤ c * ((D.inf' hDne (fun d ↦ d ^ (j d)) : ℕ) : ℝ)) :
    (n : ℝ) ≤ c * ((D.inf' hDne (fun d ↦ d ^ (j d)) : ℕ) : ℝ) *
      ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ := by
  obtain ⟨f, hf, rfl⟩ := by
    rw [Set.mem_finsetSum] at hn
    exact hn
  set Y := D.inf' hDne (fun d ↦ d ^ (j d))
  have hfd : ∀ d ∈ D, (f d : ℝ) ≤ c * (Y : ℝ) * ((d : ℝ) - 1)⁻¹ := by
    intro d hd
    have h1 : f d ≤ ∑ d ∈ D, f d := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
    have h2 : f d < d ^ (j d) := lt_of_le_of_lt h1 (lt_of_lt_of_le hY (Finset.inf'_le _ hd))
    have h3 := le_div_of_mem_sumsOfDistinctPowers (by have := hD d hd; omega) (hf hd) h2
    have hdpos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
      linarith
    have h5 : (d : ℝ) ^ (j d) / ((d : ℝ) - 1) ≤ c * (Y : ℝ) / ((d : ℝ) - 1) :=
      div_le_div_of_nonneg_right (hrow d hd) hdpos.le
    simp only [div_eq_mul_inv] at h3 h5
    linarith
  calc ((∑ d ∈ D, f d : ℕ) : ℝ) = ∑ d ∈ D, (f d : ℝ) := by simp
    _ ≤ ∑ d ∈ D, c * (Y : ℝ) * ((d : ℝ) - 1)⁻¹ := Finset.sum_le_sum hfd
    _ = c * (Y : ℝ) * ∑ d ∈ D, ((d : ℝ) - 1)⁻¹ := by rw [Finset.mul_sum]

/-! ### The converse -/
/-- Necessity of `σ ≥ 1`: if all sufficiently large integers are sums of distinct powers of the
bases in `D`, then `∑_{d ∈ D} 1/(d−1) ≥ 1`. -/
theorem sigma_ge_one_of_eventually {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0) :
    1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    have h1 := hN (N + 1) (by omega)
    rw [Set.mem_finsetSum] at h1
    obtain ⟨g, _, hg⟩ := h1
    simp at hg
  by_contra hσ
  set σ : ℝ := ∑ d ∈ D, ((d : ℝ) - 1)⁻¹
  have hcast : ((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) : ℝ) = σ := by
    simp only [σ]
    push_cast
    rfl
  have hσ1 : σ < 1 := by
    have h1 : ((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) : ℝ) < 1 := by
      have : (∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) < 1 := lt_of_not_ge hσ
      exact_mod_cast this
    linarith
  have hσ0 : 0 < σ := by
    obtain ⟨d₀, hd₀⟩ := hDne
    have hd₀' : (3 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hD d₀ hd₀
    have hpos : 0 < ((d₀ : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hle : ((d₀ : ℝ) - 1)⁻¹ ≤ σ :=
      Finset.single_le_sum (f := fun d : ℕ ↦ ((d : ℝ) - 1)⁻¹)
        (fun d hd ↦ by
          have h1 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
          exact inv_nonneg.mpr (by linarith)) hd₀
    linarith
  set ε : ℝ := Real.log (1 / σ) / 4
  have hε : 0 < ε := by
    have h1 : 1 < 1 / σ := one_lt_div hσ0 |>.mpr hσ1
    have h2 : 0 < Real.log (1 / σ) := Real.log_pos h1
    change 0 < Real.log (1 / σ) / 4
    linarith
  set c : ℝ := Real.exp (2 * ε)
  have hcσ : c * σ < 1 := by
    have h1 : Real.exp (2 * ε) < 1 / σ := by
      rw [← Real.lt_log_iff_exp_lt (div_pos one_pos hσ0)]
      have h2 : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_div hσ0 |>.mpr hσ1)
      change 2 * (Real.log (1 / σ) / 4) < Real.log (1 / σ)
      linarith
    calc Real.exp (2 * ε) * σ < (1 / σ) * σ := mul_lt_mul_of_pos_right h1 hσ0
      _ = 1 := one_div_mul_cancel (ne_of_gt hσ0)
  have h1cσ : 0 < 1 - c * σ := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  set R : ℝ := max ((N : ℝ) + 1) (2 / (1 - c * σ))
  have hR1 : 1 ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hR2 : 2 / (1 - c * σ) ≤ R := le_max_right _ _
  obtain ⟨t, j, htM, happrox⟩ :=
    exists_approx (fun d hd ↦ by have := hD d hd; omega) hε (Real.log R + ε + 1)
  set Y : ℕ := D.inf' hDne (fun d ↦ d ^ (j d))
  have hYrow : ∀ d ∈ D, Real.exp (t - ε) ≤ (d : ℝ) ^ (j d) := by
    intro d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have h1 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
      linarith
    have h1 : t - ε < (j d : ℝ) * Real.log (d : ℝ) := by
      have := (abs_lt.mp (happrox d hd)).1
      linarith
    have h2 : (d : ℝ) ^ (j d) = Real.exp ((j d : ℝ) * Real.log (d : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hdpos]
    rw [h2]
    exact Real.exp_le_exp.mpr h1.le
  have hYge : Real.exp (t - ε) ≤ (Y : ℝ) := by
    set K : ℕ := ⌈Real.exp (t - ε)⌉₊
    have hK : ∀ d ∈ D, K ≤ d ^ (j d) := fun d hd ↦ by
      have h1 : Real.exp (t - ε) ≤ ((d ^ (j d) : ℕ) : ℝ) := by
        simpa using hYrow d hd
      exact_mod_cast Nat.ceil_le.mpr h1
    have hKY : K ≤ Y := Finset.le_inf' _ _ hK
    have h1 : Real.exp (t - ε) ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hKY
    linarith
  have hrow : ∀ d ∈ D, (d : ℝ) ^ (j d) ≤ c * (Y : ℝ) := by
    intro d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have h1 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD d hd
      linarith
    have h1 : (j d : ℝ) * Real.log (d : ℝ) < t + ε := by
      have := (abs_lt.mp (happrox d hd)).2
      linarith
    have h2 : (d : ℝ) ^ (j d) = Real.exp ((j d : ℝ) * Real.log (d : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hdpos]
    calc (d : ℝ) ^ (j d) = Real.exp ((j d : ℝ) * Real.log (d : ℝ)) := h2
      _ ≤ Real.exp (t + ε) := Real.exp_le_exp.mpr h1.le
      _ = Real.exp (2 * ε) * Real.exp (t - ε) := by rw [← Real.exp_add]; ring_nf
      _ = c * Real.exp (t - ε) := rfl
      _ ≤ c * (Y : ℝ) := mul_le_mul_of_nonneg_left hYge (Real.exp_nonneg _)
  have hYbig : R ≤ (Y : ℝ) := by
    have h1 : Real.log R + 1 ≤ t - ε := by linarith
    have h2 : Real.exp (Real.log R + 1) ≤ Real.exp (t - ε) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (Real.log R + 1) = R * Real.exp 1 := by
      rw [Real.exp_add, Real.exp_log hRpos]
    have h4 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h5 : R ≤ R * Real.exp 1 := by
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * Real.exp 1 := mul_le_mul_of_nonneg_left h4 hRpos.le
    linarith
  have hNY : N + 1 ≤ Y := by
    have h1 : ((N : ℝ) + 1) ≤ R := le_max_left _ _
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ (Y : ℝ) := by
      have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      linarith
    exact_mod_cast h2
  set n : ℕ := Y - 1
  have hnN : N ≤ n := by omega
  have hn : n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 := hN n hnN
  have hnY : n < Y := by omega
  have hgap := le_of_mem_of_lt_inf hD hDne j hn hnY hrow
  have hncast : (n : ℝ) = (Y : ℝ) - 1 := by
    have h1 : 1 ≤ Y := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hYc : 1 < (Y : ℝ) * (1 - c * σ) := by
    have h1 : 2 / (1 - c * σ) * (1 - c * σ) ≤ (Y : ℝ) * (1 - c * σ) :=
      mul_le_mul_of_nonneg_right (hR2.trans hYbig) h1cσ.le
    have h2 : 2 / (1 - c * σ) * (1 - c * σ) = 2 := div_mul_cancel₀ 2 (ne_of_gt h1cσ)
    linarith
  have hlt : c * (Y : ℝ) * σ < (Y : ℝ) - 1 := by linarith
  linarith

/-- The necessary condition `σ ≥ 1` for an arbitrary cutoff `k`: a positive cutoff only removes
powers, so eventual representability for `k` implies eventual representability for `0`. -/
theorem sigma_ge_one_of_eventually_k {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (k : ℕ)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) :
    1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  refine sigma_ge_one_of_eventually hD ?_
  filter_upwards [h] with n hn
  rw [Set.mem_finsetSum] at hn ⊢
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨f, fun {d} hd ↦ sumsOfDistinctPowers_anti d (Nat.zero_le k) (hf hd), rfl⟩

end Erdos124
