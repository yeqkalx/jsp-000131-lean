import Erdos124

open Filter
open scoped Pointwise

#check @Erdos124.sumsOfDistinctPowers
#check @Erdos124.erdos124_ne_zero
#print axioms Erdos124.erdos124_ne_zero

-- Type of the reference declaration from `refs/124.lean`:
--   ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
--     ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k
example :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      D.gcd id = 1 → ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  @Erdos124.erdos124_ne_zero
