module

public import Mathlib

/-!
# Erdős Problem 124: one power block plus a part with reciprocal sum above 1

Write `σ(X) = ∑_{x ∈ X} 1 / (x - 1)`. Let `D` be a finite set of integers `≥ 3` and
`D = C ⊔ E`, where `C` is a nonempty set of powers `h ^ a` (`a ≥ 1`) of one integer `h` with
`2 σ(C) ≥ 1`, `σ(E) > 1`, and some element of `E` is coprime to `h`. Then for every `k ≠ 0`
all sufficiently large integers are sums of distinct powers `d ^ j` with `d ∈ D` and `j ≥ k`
(each pair `(d, j)` used at most once). The case `C = {3}` gives every `D` with `3 ∈ D`,
`gcd D = 1` and `σ(D) > 3 / 2`.

The definition and both statements are those of `FormalConjectures/ErdosProblems/124.lean` in
google-deepmind/formal-conjectures (the variants proposed in PR #8279).
-/

@[expose] public section

open Filter Finset
open scoped Pointwise

namespace Erdos124

/-- The set of integers which are the sum of distinct powers `d ^ i` with `i ≥ k`. -/
def sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {x | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = x}

/-- One block of powers of `h` with `2 σ(C) ≥ 1`, plus a part `E = D \ C` with `σ(E) > 1` and an
element coprime to `h`, suffices for every cutoff `k ≠ 0`. -/
theorem erdos124.variants.ne_zero_of_power_block :
    ∀ k ≠ 0, ∀ D C : Finset ℕ, ∀ h : ℕ, (∀ d ∈ D, 3 ≤ d) → C ⊆ D → C.Nonempty →
      (∀ x ∈ C, ∃ a ≥ 1, x = h ^ a) → 1 ≤ 2 * ∑ d ∈ C, (d - 1 : ℚ)⁻¹ →
      1 < ∑ d ∈ D \ C, (d - 1 : ℚ)⁻¹ → (∃ c ∈ D \ C, c.Coprime h) →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  sorry

/-- The case `C = {3}`: `3 ∈ D`, `gcd D = 1` and `σ(D) > 3 / 2` suffice for every `k ≠ 0`. -/
theorem erdos124.variants.ne_zero_of_three_mem :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 3 ∈ D → 3 / 2 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      D.gcd id = 1 → ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  sorry

end Erdos124
