import Erdos124.Defs
import Erdos124.Propagation

/-!
# §27 (seed interval): the purely combinatorial seed-interval statement is false

The remaining gap of the project was the following "seed interval" statement:

```lean
theorem seed_interval {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hgcd : D.gcd id = 1) (k : ℕ) :
    ∃ (a Y₀ : ℕ), 0 < a ∧ ∀ Y ≥ Y₀, ∀ n, a ≤ n →
      n + a ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n
```

It carries **no** `σ ≥ 1` hypothesis, and it is false in that generality: the instance
`D = {4, 9}` satisfies all three hypotheses and refutes it for **every** cutoff `k`
(`seed_interval_false_four_nine`, `seed_interval_false`).

## The obstruction

A label set with `N` labels has at most `2 ^ N` subset sums, so if its subset sums contain
`[a, C − a]` then `C + 1 ≤ 2 ^ N + 2a` (`cover_le_two_pow_card`).  At the cap `Y = 2 ^ m` a row
of base `d ≥ 2 ^ t` contributes at most `m / t + 1` labels (`card_row_le`), so the label count is
at most `m · ρ + |D|` with `ρ = ∑_{d ∈ D} 1 / t_d`, while the total weight grows like `2 ^ m`.
Whenever `ρ < 1` the label count grows too slowly and the required `a` would have to tend to
infinity (`seed_interval_false_of_row_bound`).

The counterexample has `σ({4,9}) = 1/3 + 1/8 = 11/24 < 1` (`sigma_four_nine_lt_one`), so it does
not contradict Erdős 124: the manuscript's analytic core is only used under `σ ≥ 1`.  Note that
`σ(D) ≤ ∑_{d ∈ D} 1 / log₂ d`, so the hypothesis `σ ≥ 1` does exclude this counting obstruction.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Seed

/-! ### The general counting obstruction -/

/-- The subset sums of a label set take at most `2 ^ s.card` distinct values. -/
theorem card_image_subsetSums_le (s : Finset (ℕ × ℕ)) :
    (s.powerset.image (fun u ↦ ∑ p ∈ u, labelWeight p)).card ≤ 2 ^ s.card := by
  calc (s.powerset.image (fun u ↦ ∑ p ∈ u, labelWeight p)).card
      ≤ s.powerset.card := Finset.card_image_le
    _ = 2 ^ s.card := Finset.card_powerset s

/-- **Counting obstruction.**  If the subset sums of `s` cover `[a, C − a]`, where `C` is the total
weight of `s`, then `C + 1 ≤ 2 ^ s.card + 2 * a`. -/
theorem cover_le_two_pow_card (s : Finset (ℕ × ℕ)) (a : ℕ)
    (hcover : ∀ n, a ≤ n → n + a ≤ ∑ p ∈ s, labelWeight p →
      ∃ u ⊆ s, ∑ p ∈ u, labelWeight p = n) :
    (∑ p ∈ s, labelWeight p) + 1 ≤ 2 ^ s.card + 2 * a := by
  by_cases h : a + a ≤ ∑ p ∈ s, labelWeight p
  · have hsub : Finset.Icc a ((∑ p ∈ s, labelWeight p) - a) ⊆
        s.powerset.image (fun u ↦ ∑ p ∈ u, labelWeight p) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      obtain ⟨u, hus, hu⟩ := hcover n hn1 (by omega)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_powerset.mpr hus, hu⟩
    have hcard : (Finset.Icc a ((∑ p ∈ s, labelWeight p) - a)).card ≤ 2 ^ s.card :=
      (Finset.card_le_card hsub).trans (card_image_subsetSums_le s)
    rw [Nat.card_Icc] at hcard
    have hd0 : 0 < 2 ^ s.card := Nat.two_pow_pos s.card
    omega
  · have hd0 : 0 < 2 ^ s.card := Nat.two_pow_pos s.card
    omega

/-! ### Counting the labels below a cap -/

/-- The labels below `M` are counted row by row. -/
theorem card_labelsBelow (D : Finset ℕ) (k M : ℕ) :
    (labelsBelow D k M).card =
      ∑ d ∈ D, ((Finset.range (M + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < M)).card := by
  unfold labelsBelow
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labelWeight]
  rfl

/-- A row of base `d ≥ 2 ^ t` contributes at most `m / t + 1` labels below the cap `2 ^ m`. -/
theorem card_row_le (k m t d : ℕ) (ht : 1 ≤ t) (hd : 2 ^ t ≤ d) :
    ((Finset.range (2 ^ m + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < 2 ^ m)).card ≤ m / t + 1 := by
  have hsub : (Finset.range (2 ^ m + 1)).filter (fun j ↦ k ≤ j ∧ d ^ j < 2 ^ m) ⊆
      Finset.Ico 0 (m / t + 1) := by
    intro j hj
    obtain ⟨_, _, hjlt⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_Ico]
    refine ⟨Nat.zero_le j, ?_⟩
    have h1 : 2 ^ (t * j) ≤ d ^ j := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hd j
    have h2 : 2 ^ (t * j) < 2 ^ m := lt_of_le_of_lt h1 hjlt
    have h3 : t * j < m := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have ht0 : 0 < t := by omega
    have h4 : j ≤ m / t := by
      have e : t * j / t = j := Nat.mul_div_right j ht0
      rw [← e]
      exact Nat.div_le_div_right (by omega)
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

/-! ### The seed interval fails when the rows grow too fast -/

/-- **The seed-interval statement fails for every `D` whose rows grow too fast.**  If each
`d ∈ D` satisfies `d ≥ 2 ^ (t d)` for some `t d ≥ 1`, if `∑_{d ∈ D} 1 / t d < 1`, and if the total
weight of the labels below `2 ^ m` is at least `2 ^ (m - 2)` for all `m ≥ m₀`, then for every
cutoff `k` there is no constant `a` such that the subset sums of the labels below `Y` contain
`[a, C_Y − a]` for all large `Y`. -/
theorem seed_interval_false_of_row_bound {D : Finset ℕ} (k : ℕ) (t : ℕ → ℕ) (m₀ : ℕ)
    (ht : ∀ d ∈ D, 1 ≤ t d) (hd : ∀ d ∈ D, 2 ^ (t d) ≤ d)
    (hρ : ∑ d ∈ D, (1 : ℚ) / (t d : ℚ) < 1)
    (hC : ∀ m : ℕ, m₀ ≤ m → 2 ^ (m - 2) ≤ ∑ q ∈ labelsBelow D k (2 ^ m), labelWeight q) :
    ¬ ∃ (a Y₀ : ℕ), 0 < a ∧ ∀ Y ≥ Y₀, ∀ n, a ≤ n →
      n + a ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n := by
  rintro ⟨a, Y₀, ha, hcover⟩
  set ρ : ℚ := ∑ d ∈ D, (1 : ℚ) / (t d : ℚ)
  have hρ' : 0 < 1 - ρ := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (((D.card : ℚ) + 3) / (1 - ρ))
  let m := max (max (max (max q m₀) 4) (Nat.log 2 Y₀ + 1)) (Nat.log 2 (2 * a) + 4)
  have hmq : q ≤ m := by
    have : q ≤ max q m₀ := le_max_left _ _
    have : q ≤ max (max q m₀) 4 := le_trans this (le_max_left _ _)
    have : q ≤ max (max (max q m₀) 4) (Nat.log 2 Y₀ + 1) := le_trans this (le_max_left _ _)
    exact le_trans this (le_max_left _ _)
  have hm0 : m₀ ≤ m := by
    have : m₀ ≤ max q m₀ := le_max_right _ _
    have : m₀ ≤ max (max q m₀) 4 := le_trans this (le_max_left _ _)
    have : m₀ ≤ max (max (max q m₀) 4) (Nat.log 2 Y₀ + 1) := le_trans this (le_max_left _ _)
    exact le_trans this (le_max_left _ _)
  have hm4 : 4 ≤ m := by
    have : 4 ≤ max (max q m₀) 4 := le_max_right _ _
    have : 4 ≤ max (max (max q m₀) 4) (Nat.log 2 Y₀ + 1) := le_trans this (le_max_left _ _)
    exact le_trans this (le_max_left _ _)
  have hmYlog : Nat.log 2 Y₀ + 1 ≤ m := by
    have : Nat.log 2 Y₀ + 1 ≤ max (max (max q m₀) 4) (Nat.log 2 Y₀ + 1) := le_max_right _ _
    exact le_trans this (le_max_left _ _)
  have hmalog : Nat.log 2 (2 * a) + 4 ≤ m := le_max_right _ _
  have hmY : Y₀ ≤ 2 ^ m := by
    have h1 : Y₀ < 2 ^ (Nat.log 2 Y₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y₀
    have h2 : 2 ^ (Nat.log 2 Y₀ + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by norm_num) hmYlog
    omega
  have h2a : 2 * a ≤ 2 ^ (m - 3) := by
    have h1 : 2 * a < 2 ^ (Nat.log 2 (2 * a) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * a)
    have h2 : Nat.log 2 (2 * a) + 1 ≤ m - 3 := by omega
    have h3 : 2 ^ (Nat.log 2 (2 * a) + 1) ≤ 2 ^ (m - 3) :=
      Nat.pow_le_pow_right (by norm_num) h2
    omega
  -- the number of labels below `2 ^ m`
  have hN : (labelsBelow D k (2 ^ m)).card ≤ ∑ d ∈ D, (m / t d + 1) := by
    rw [card_labelsBelow]
    exact Finset.sum_le_sum fun d hd' ↦ card_row_le k m (t d) d (ht d hd') (hd d hd')
  have hNq : ((labelsBelow D k (2 ^ m)).card : ℚ) ≤ (m : ℚ) * ρ + (D.card : ℚ) := by
    have h1 : ((labelsBelow D k (2 ^ m)).card : ℚ) ≤
        ∑ d ∈ D, ((m : ℚ) / (t d : ℚ) + 1) := by
      have hcast : ((labelsBelow D k (2 ^ m)).card : ℚ) ≤
          ((∑ d ∈ D, (m / t d + 1) : ℕ) : ℚ) := by exact_mod_cast hN
      refine le_trans hcast ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun d hd' ↦ ?_
      have htpos : (0 : ℚ) < (t d : ℚ) := by
        have h0 : 0 < t d := by have := ht d hd'; omega
        exact_mod_cast h0
      have hdiv : ((m / t d : ℕ) : ℚ) ≤ (m : ℚ) / (t d : ℚ) := by
        rw [le_div_iff₀ htpos]
        have h := Nat.div_mul_le_self m (t d)
        exact_mod_cast h
      push_cast
      linarith
    have h2 : ∑ d ∈ D, ((m : ℚ) / (t d : ℚ) + 1) = (m : ℚ) * ρ + (D.card : ℚ) := by
      simp only [ρ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hmρ : (D.card : ℚ) + 3 < (m : ℚ) * (1 - ρ) := by
    have h1 : ((D.card : ℚ) + 3) / (1 - ρ) < (q : ℚ) := hq
    have h2 : ((D.card : ℚ) + 3) / (1 - ρ) < (m : ℚ) :=
      lt_of_lt_of_le h1 (by exact_mod_cast hmq)
    exact (div_lt_iff₀ hρ').mp h2
  have hN3 : (labelsBelow D k (2 ^ m)).card ≤ m - 3 := by
    have h1 : ((labelsBelow D k (2 ^ m)).card : ℚ) ≤ (m : ℚ) - 3 := by linarith
    have h2 : ((m - 3 : ℕ) : ℚ) = (m : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ m)]
      norm_num
    have h3 : ((labelsBelow D k (2 ^ m)).card : ℚ) ≤ ((m - 3 : ℕ) : ℚ) := by linarith
    exact_mod_cast h3
  -- the total weight of the labels below `2 ^ m`
  have hC : 2 ^ (m - 2) ≤ ∑ q ∈ labelsBelow D k (2 ^ m), labelWeight q := hC m hm0
  have hX : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega]
    rw [pow_add, pow_one, mul_comm]
  -- the counting obstruction contradicts the assumed cover
  have hcount := cover_le_two_pow_card (labelsBelow D k (2 ^ m)) a (hcover (2 ^ m) hmY)
  have hNpow : 2 ^ (labelsBelow D k (2 ^ m)).card ≤ 2 ^ (m - 3) :=
    Nat.pow_le_pow_right (by norm_num) hN3
  omega

/-! ### The counterexample `D = {4, 9}` -/

/-- The total weight of the labels of `{4, 9}` below `2 ^ m` is at least `2 ^ (m - 2)` once
`4 * k + 4 ≤ m`. -/
theorem sum_labelsBelow_four_nine_ge (k m : ℕ) (hm : 4 * k + 4 ≤ m) :
    2 ^ (m - 2) ≤ ∑ q ∈ labelsBelow {4, 9} k (2 ^ m), labelWeight q := by
  have hsum : ∑ q ∈ labelsBelow {4, 9} k (2 ^ m), labelWeight q =
      powSumFrom 4 k (2 ^ m) + powSumFrom 9 k (2 ^ m) := by
    have h := sum_labelsBelow {4, 9} k (2 ^ m) (fun d j ↦ d ^ j)
    simpa [labelWeight, powSumFrom, Finset.sum_pair (by decide : (4 : ℕ) ≠ 9)] using h
  rw [hsum]
  have hw1 : 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Nat.two_pow_pos m)
  have h4 : 2 ^ m - 4 ^ k ≤ 3 * powSumFrom 4 k (2 ^ m) :=
    mul_powSumFrom_ge k (by norm_num) hw1
  have h9 : 2 ^ m - 9 ^ k ≤ 8 * powSumFrom 9 k (2 ^ m) :=
    mul_powSumFrom_ge k (by norm_num) hw1
  have h4' : 8 * (2 ^ m - 4 ^ k) ≤ 24 * powSumFrom 4 k (2 ^ m) := by omega
  have h9' : 3 * (2 ^ m - 9 ^ k) ≤ 24 * powSumFrom 9 k (2 ^ m) := by omega
  have hkey : 8 * 4 ^ k + 3 * 9 ^ k ≤ 5 * 2 ^ m := by
    have h1 : 4 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h2 : 9 ^ k ≤ 2 ^ (4 * k) := by
      have h : 9 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
      rwa [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul] at h
    have h3 : 11 * 2 ^ (4 * k) ≤ 5 * 2 ^ m := by
      have hsplit : 2 ^ m = 2 ^ (4 * k) * 2 ^ (m - 4 * k) := by
        rw [← pow_add, show 4 * k + (m - 4 * k) = m by omega]
      have hge : 11 ≤ 5 * 2 ^ (m - 4 * k) := by
        have hgap : 4 ≤ m - 4 * k := by omega
        have h16 : 16 ≤ 2 ^ (m - 4 * k) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (m - 4 * k) := Nat.pow_le_pow_right (by norm_num) hgap
        omega
      rw [hsplit]
      calc 11 * 2 ^ (4 * k) ≤ 5 * 2 ^ (m - 4 * k) * 2 ^ (4 * k) :=
            Nat.mul_le_mul_right _ hge
        _ = 5 * (2 ^ (4 * k) * 2 ^ (m - 4 * k)) := by ring
    omega
  have hX : 24 * 2 ^ (m - 2) = 6 * 2 ^ m := by
    have : 2 ^ m = 4 * 2 ^ (m - 2) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega]
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
    omega
  omega

/-- The instance `D = {4, 9}` satisfies all the hypotheses of the seed-interval statement. -/
theorem four_nine_valid : (∀ d ∈ ({4, 9} : Finset ℕ), 3 ≤ d) ∧
    ({4, 9} : Finset ℕ).Nonempty ∧ ({4, 9} : Finset ℕ).gcd id = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- The reciprocal sum of the counterexample is below one, so this is not a counterexample to
Erdős 124 itself. -/
theorem sigma_four_nine_lt_one : (∑ d ∈ ({4, 9} : Finset ℕ), (d - 1 : ℚ)⁻¹) < 1 := by
  rw [Finset.sum_pair (by decide)]
  norm_num

/-- **Counterexample to the seed interval.**  For `D = {4, 9}` and every cutoff `k` there is no
constant `a` such that the subset sums of the labels below `Y` contain `[a, C_Y − a]` for all
large `Y`. -/
theorem seed_interval_false_four_nine (k : ℕ) :
    ¬ ∃ (a Y₀ : ℕ), 0 < a ∧ ∀ Y ≥ Y₀, ∀ n, a ≤ n →
      n + a ≤ ∑ q ∈ labelsBelow {4, 9} k Y, labelWeight q →
      ∃ u ⊆ labelsBelow {4, 9} k Y, ∑ q ∈ u, labelWeight q = n := by
  refine seed_interval_false_of_row_bound k (fun d ↦ if d = 4 then 2 else 3) (4 * k + 4)
    (by decide) (by decide) ?_ ?_
  · rw [Finset.sum_pair (by decide)]
    have e4 : (if (4 : ℕ) = 4 then 2 else 3) = 2 := by decide
    have e9 : (if (9 : ℕ) = 4 then 2 else 3) = 3 := by decide
    rw [e4, e9]
    norm_num
  · intro m hm
    exact sum_labelsBelow_four_nine_ge k m (by omega)

/-- The seed-interval statement of §27 is false as stated (it has no `σ ≥ 1` hypothesis). -/
theorem seed_interval_false :
    ¬ ∀ {D : Finset ℕ}, (∀ d ∈ D, 3 ≤ d) → D.Nonempty → D.gcd id = 1 → ∀ k : ℕ,
      ∃ (a Y₀ : ℕ), 0 < a ∧ ∀ Y ≥ Y₀, ∀ n, a ≤ n →
        n + a ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
        ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n := by
  intro h
  exact seed_interval_false_four_nine 1
    (h four_nine_valid.1 four_nine_valid.2.1 four_nine_valid.2.2 1)

end Erdos124.Paper.Seed
