import Erdos124.Defs

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# Necessary conditions

For a positive cutoff `k ≥ 1` every represented integer is divisible by `gcd D`, so a representation
of all sufficiently large integers forces `gcd D = 1`.
-/

theorem dvd_mem_sumsOfDistinctPowers {d k g : ℕ} (hg : g ∣ d) (hk : 1 ≤ k) :
    ∀ x ∈ sumsOfDistinctPowers d k, g ∣ x := by
  rintro x ⟨s, hs, rfl⟩
  refine Finset.dvd_sum fun j hj ↦ ?_
  exact dvd_pow hg (by have := hs j hj; omega)

theorem dvd_mem_finsetSum {D : Finset ℕ} {k g : ℕ} (hD : ∀ d ∈ D, g ∣ d) (hk : 1 ≤ k) :
    ∀ x ∈ ∑ d ∈ D, sumsOfDistinctPowers d k, g ∣ x := by
  intro x hx
  rw [Set.mem_finsetSum] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  exact Finset.dvd_sum fun d hd ↦ dvd_mem_sumsOfDistinctPowers (hD d hd) hk (f d) (hf hd)

/-- Necessity of the gcd condition for a positive cutoff. -/
theorem gcd_eq_one_of_eventually {D : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) : D.gcd id = 1 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hmem : ∀ n ≥ N, D.gcd id ∣ n := by
    intro n hn
    have hn' := hN n hn
    rw [Set.mem_finsetSum] at hn'
    obtain ⟨f, hf, rfl⟩ := hn'
    exact Finset.dvd_sum fun d hd ↦
      dvd_mem_sumsOfDistinctPowers (Finset.gcd_dvd hd) hk (f d) (hf hd)
  have h1 : D.gcd id ∣ 1 := by
    have h2 : D.gcd id ∣ (N + 1) - N :=
      Nat.dvd_sub (hmem (N + 1) (by omega)) (hmem N le_rfl)
    have h3 : (N + 1) - N = 1 := by omega
    rwa [h3] at h2
  exact Nat.eq_one_of_dvd_one h1

end Erdos124
