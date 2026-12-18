import Erdos124.Defs
import Erdos124.Zero
import Erdos124.Propagation
import Erdos124.Necessity
import Erdos124.Converse
import Erdos124.Gadgets
import Erdos124.Lead.Variants

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# Erdős 124 (JSP-000131)

`sumsOfDistinctPowers d k` is the set of integers whose base-`d` expansion uses only the digits
`0, 1` and is divisible by `d ^ k`.

## What is proved here

* `erdos124_zero` — the zero cutoff: if `∑_{d ∈ D} 1/(d−1) ≥ 1` then **every** nonnegative
  integer is a sum of distinct powers, with no gcd hypothesis (`Erdos124/Zero.lean`).
* `sigma_ge_one_of_eventually` — the converse: if all sufficiently large integers are sums of
  distinct powers then `∑_{d ∈ D} 1/(d−1) ≥ 1` (`Erdos124/Converse.lean`).
* `erdos124_zero_iff` — the two directions together: the `k = 0` statement holds eventually
  **iff** `∑_{d ∈ D} 1/(d−1) ≥ 1`.
* `gcd_eq_one_of_eventually` — for `k ≥ 1` the gcd condition is necessary
  (`Erdos124/Necessity.lean`).
* `necessary_conditions` — both necessary conditions for a positive cutoff.
* `erdos124_ne_zero_of_cap_cover` — the deterministic reduction for the positive cutoff: the main
  statement follows from the analytic cap-cover property `CapCover` (`Erdos124/Propagation.lean`).
* `erdos124_ne_zero_of_sigma_gt_one` — for `σ > 1` the margin half of `CapCover` is automatic, so
  only the cap-cover property itself is needed.
* `erdos124_ne_zero_of_gadgets` — **Graham's scheme** (`Erdos124/Gadgets.lean`): for `σ > 1` the
  main statement follows from `GadgetCover D k`, i.e. from a finite family of difference-one
  gadgets whose deletion from the cap preserves the gap bound.
* `erdos124_ne_zero_of_power_block` — **unconditional** positive-cutoff theorem for the
  power-block family: `D = C ⊔ E` with `C` a nonempty block of powers of one `h`, `2 σ(C) ≥ 1`,
  `σ(E) > 1` and some `c ∈ E` coprime to `h`.
* `erdos124_ne_zero_of_three_mem` — **unconditional** positive-cutoff theorem for `3 ∈ D`,
  `σ(D) > 3/2`, `gcd D = 1`.

## What is not proved here

`erdos124_ne_zero` itself, i.e. the cap-cover property.  By Graham's scheme the cap-cover property
is equivalent to producing, at *sparse* scales, disjoint **difference-one gadgets**: pairs `(U, V)`
of label sets with `∑ U = ∑ V + 1`.  The number of gadgets needed is the gap constant
`⌈∑_{d} d ^ k / (d − 1)⌉`, so it is finite; the difficulty is that the gadget labels must sit at
cluster scales (values where every `d ∈ D` has a power close by), otherwise deleting them destroys
the gap bound.  For the power-block family the gadgets come from Euler's theorem
(`c ^ e ≡ 1 mod h ^ K`) together with signed completeness of the block `2 σ(C) ≥ 1`, and that is
`erdos124_ne_zero_of_power_block` above.  In general — for instance for `{3, 4, 7}`, where
`σ = 1` and no block has `2 σ(C) ≥ 1` with `σ(E) > 1` — no such structural construction is known:
the manuscript `paper/Powers.tex` replaces it by the Fourier/entropy estimates of §§3–21, the
fractal dimension results of Shmerkin and of Corso–Shmerkin, the CP-distribution projection theorem
of Meng Wu, Matveev's bounds for linear forms in logarithms, and the transfer-operator certificate
of Appendix A.  None of these is available in Mathlib.  Note that the statement is listed as
`category research open` in `google-deepmind/formal-conjectures`.
-/

/-- Erdős 124 for `k = 0`, in the form of the formal-conjectures statement.  (`erdos124_zero`
from `Erdos124/Zero.lean` is the same theorem in curried form.) -/
theorem erdos124_zero_forall :
    ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 :=
  fun D hD hσ ↦ erdos124_zero D hD hσ

/-- Erdős 124 converse, in the form of the formal-conjectures statement: the condition
`∑_{d ∈ D} 1/(d−1) ≥ 1` is necessary.  (Pomerance's argument, `Erdos124/Converse.lean`.) -/
theorem erdos124_converse {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0) :
    1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ :=
  sigma_ge_one_of_eventually hD h

/-- The complete `k = 0` case of Erdős 124: eventual representability is equivalent to
`∑_{d ∈ D} 1/(d−1) ≥ 1`. -/
theorem erdos124_zero_iff (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) :
    (∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0) ↔ 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ :=
  ⟨sigma_ge_one_of_eventually hD, fun hσ ↦ erdos124_zero D hD hσ⟩

/-- Both necessary conditions for a positive cutoff: `gcd D = 1` and `∑_{d ∈ D} 1/(d−1) ≥ 1`. -/
theorem necessary_conditions {D : Finset ℕ} {k : ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hk : k ≠ 0)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k) :
    D.gcd id = 1 ∧ 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ :=
  ⟨gcd_eq_one_of_eventually (by omega) h, sigma_ge_one_of_eventually_k hD k h⟩

/-- **Unconditional positive-cutoff result** (power-block variant, `erdos124.variants.ne_zero_of_power_block`):
let `D = C ⊔ E` where `C` is a nonempty block of powers of one `h` with `2 σ(C) ≥ 1`, `σ(E) > 1`,
and some `c ∈ E` is coprime to `h`.  Then the positive-cutoff statement holds for every `k ≠ 0`.

The proof is Graham's scheme (unit gadgets from `c ^ e ≡ 1 mod h ^ K` plus a gap-stable deletion
of the coins `c ^ e`), formalized in `Erdos124/Lead/PowerBlock.lean`, which is adapted from
`mnn31/erdos-124-palomar` (Apache-2.0, commit `0398a964e39e3d42b979b819f67ce02416d027ec`). -/
theorem erdos124_ne_zero_of_power_block :
    ∀ k ≠ 0, ∀ D C : Finset ℕ, ∀ h : ℕ, (∀ d ∈ D, 3 ≤ d) → C ⊆ D → C.Nonempty →
      (∀ x ∈ C, ∃ a ≥ 1, x = h ^ a) → 1 ≤ 2 * ∑ d ∈ C, (d - 1 : ℚ)⁻¹ →
      1 < ∑ d ∈ D \ C, (d - 1 : ℚ)⁻¹ → (∃ c ∈ D \ C, c.Coprime h) →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
  Erdos124.Lead.ne_zero_of_power_block

/-- **Unconditional positive-cutoff result** (`erdos124.variants.ne_zero_of_three_mem`): if `3 ∈ D`,
`σ(D) > 3/2` and `gcd D = 1`, then the positive-cutoff statement holds for every `k ≠ 0`.  This is
the case `C = {3}` of `erdos124_ne_zero_of_power_block`. -/
theorem erdos124_ne_zero_of_three_mem :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 3 ∈ D →
      3 / 2 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
  Erdos124.Lead.ne_zero_of_three_mem

/-- The analytic cap-cover property: for some edge `E`, the subset sums of the labels below `Y`
cover `[E, C_k(Y) − E]` for every large `Y`, and every further label satisfies the propagation
margin. -/
def CapCover (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ E : ℕ, ∀ᶠ Y in atTop,
    (∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n) ∧
    (∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1)

/-- The deterministic reduction: `CapCover` implies the positive-cutoff statement. -/
theorem erdos124_ne_zero_of_cap_cover
    (hcore : ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      D.gcd id = 1 → CapCover D k) :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  intro k hk D hD hσ hgcd
  obtain ⟨E, hE⟩ := hcore k hk D hD hσ hgcd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hE
  obtain ⟨hcover, hmargin⟩ := hN N le_rfl
  have hDne : D.Nonempty := by
    rcases Finset.eq_empty_or_nonempty D with rfl | h
    · norm_num at hσ
    · exact h
  exact eventually_of_cap_cover (fun d hd ↦ by have := hD d hd; omega) hDne k E N hcover hmargin

/-- For `σ > 1` the propagation margin is automatic, so the cap-cover property alone suffices. -/
theorem erdos124_ne_zero_of_sigma_gt_one
    (hcore : ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      D.gcd id = 1 → ∃ E : ℕ, ∀ᶠ Y in atTop, ∀ n, E ≤ n →
        n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
        ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n) :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  intro k hk D hD hσ hgcd
  obtain ⟨E, hE⟩ := hcore k hk D hD hσ hgcd
  have hDne : D.Nonempty := by
    rcases Finset.eq_empty_or_nonempty D with rfl | h
    · norm_num at hσ
    · exact h
  exact eventually_of_cap_cover_sigma_gt_one (fun d hd ↦ by have := hD d hd; omega) hDne k E hσ hE

/--
Let `k ≠ 0` and `3 ≤ d_1 < d_2 < ⋯ < d_r` be integers of gcd equal to `1` such that
`∑_i 1/(d_i − 1) ≥ 1`.  Then all sufficiently large integers can be written as `∑_{d ∈ D} a_d`,
where each `a_d` is divisible by `d^k` and has only digits `0, 1` in base `d`.

Conjectured by Burr, Erdős, Graham and Li; the sufficiency proof is the content of
`paper/Powers.tex`.  The statement is exactly the one in `google-deepmind/formal-conjectures`;
the remaining gap is the cap-cover property, equivalently `GadgetCover` (difference-one gadgets at
cluster scales), see the module docstring. -/
theorem erdos124_ne_zero :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  sorry

end Erdos124
