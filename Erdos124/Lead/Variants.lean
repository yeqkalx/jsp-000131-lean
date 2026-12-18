import Erdos124.Lead.PowerBlock

/-!
# Solved variants

Restatements in the `Erdos124.Lead` namespace of the two verified power-block
variants (adapted from `mnn31/erdos-124-palomar`, Apache-2.0).
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-- `erdos124.variants.ne_zero_of_power_block`. -/
theorem ne_zero_of_power_block :
    ∀ k ≠ 0, ∀ D C : Finset ℕ, ∀ h : ℕ, (∀ d ∈ D, 3 ≤ d) → C ⊆ D → C.Nonempty →
      (∀ x ∈ C, ∃ a ≥ 1, x = h ^ a) → 1 ≤ 2 * ∑ d ∈ C, (d - 1 : ℚ)⁻¹ →
      1 < ∑ d ∈ D \ C, (d - 1 : ℚ)⁻¹ → (∃ c ∈ D \ C, c.Coprime h) →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
  ErdosLean.Erdos124ThmAB.erdos124.variants.ne_zero_of_power_block

/-- `erdos124.variants.ne_zero_of_three_mem`. -/
theorem ne_zero_of_three_mem :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 3 ∈ D →
      3 / 2 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
  ErdosLean.Erdos124ThmAB.erdos124.variants.ne_zero_of_three_mem

end Erdos124.Lead
