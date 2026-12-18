import Erdos124.Lead.Core

/-!
# The gcd obstruction (necessity of `D.gcd id = 1`)

For a positive cutoff `k ≥ 1`, every number represented using labels `(d, i)`
with `i ≥ k` is divisible by `d ^ k`, hence by `g = D.gcd id`.  So if all
sufficiently large integers are represented, then `g = 1`.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

theorem gcd_eq_one_of_eventually {D : Finset ℕ} {k : ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hk : k ≠ 0)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) :
    D.gcd id = 1 := by
  classical
  set g := D.gcd id with hg
  have hDne : D.Nonempty := by
    by_contra hne
    have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [Filter.eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    have h1 := hN (N + 1) (by omega)
    rw [hempty] at h1
    simp at h1
  by_contra hg1
  have hg0 : g ≠ 0 := by
    intro hg0
    obtain ⟨d, hd⟩ := hDne
    have hd0 : d = 0 := (Finset.gcd_eq_zero_iff.mp (by simpa [hg] using hg0)) d hd
    have := hD3 d hd
    omega
  have hg2 : 2 ≤ g := by
    have : 1 < g := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hg0, hg1⟩
    omega
  have hgdvd : ∀ d ∈ D, g ∣ d := by
    intro d hd
    exact Finset.gcd_dvd hd
  have hdiv : ∀ d ∈ D, ∀ a ∈ sumsOfDistinctPowers d k, g ∣ a := by
    intro d hd a ha
    rcases ha with ⟨s, hs, rfl⟩
    apply Finset.dvd_sum
    intro i hi
    have hki : k ≤ i := hs i hi
    exact dvd_pow (hgdvd d hd) (by omega)
  have hmemdiv : ∀ n, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k → g ∣ n := by
    intro n hn
    rw [Set.mem_finsetSum] at hn
    rcases hn with ⟨f, hf, rfl⟩
    apply Finset.dvd_sum
    intro d hd
    exact hdiv d hd (f d) (hf hd)
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hNle : N ≤ g * (N + 1) + 1 := by
    have h1 : N + 1 ≤ g * (N + 1) := by
      calc N + 1 = 1 * (N + 1) := by ring
        _ ≤ g * (N + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdvd : g ∣ g * (N + 1) + 1 := hmemdiv _ (hN _ hNle)
  have hg1 : g ∣ 1 := by
    have hbase : g ∣ g * (N + 1) := dvd_mul_right g (N + 1)
    have hiff : g ∣ 1 + g * (N + 1) ↔ g ∣ 1 := Nat.dvd_add_left hbase
    rw [add_comm] at hdvd
    exact hiff.mp hdvd
  have := Nat.le_of_dvd (by norm_num) hg1
  omega

end Erdos124.Lead
