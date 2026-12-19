import Erdos124.Paper.Sec27_Extend

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124

/-!
# Base certificates

Every file `Sec27_Base<tag>.lean` proves the Erdős 124 statement for one cutoff `k` and for
**every** tuple `D` containing the base `D₀` of the file, assuming `σ(D) > 1` and the capacity
inequality `Y · (σ(D) − 1) ≥ B_D(k) + 2·E − 1`, where `Y` is the cap of the seed and `E` the edge
of its seed interval.  The data of such a certificate are the base `D₀`, the edge `E` and the cap
`Y`; this file packages them together with the theorem so that a list of certificates can be
dispatched over.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

/-- A verified base seed for the cutoff `k`: the base tuple `D₀`, the edge `E` of its seed
interval at the cap `Y`, and the resulting Erdős 124 statement for every tuple containing `D₀`. -/
structure BaseCert (k : ℕ) where
  D₀ : Finset ℕ
  E : ℕ
  Y : ℕ
  thm : ∀ {D : Finset ℕ}, (∀ d ∈ D, 3 ≤ d) → D₀ ⊆ D → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
    (∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) →
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k

instance (k : ℕ) : DecidableEq (BaseCert k) := fun a b ↦
  match decEq a.D₀ b.D₀, decEq a.E b.E, decEq a.Y b.Y with
  | isTrue h1, isTrue h2, isTrue h3 => isTrue (by cases a; cases b; simp_all)
  | isFalse h1, _, _ => isFalse fun h ↦ h1 (congrArg BaseCert.D₀ h)
  | _, isFalse h2, _ => isFalse fun h ↦ h2 (congrArg BaseCert.E h)
  | _, _, isFalse h3 => isFalse fun h ↦ h3 (congrArg BaseCert.Y h)

end Erdos124.Paper
