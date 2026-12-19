import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `8`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{5..5}`, whose second element lies in `{6..7}` contains one of the bases of
`coverPairs7_8`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_8 : List (ℕ × ℕ) :=
  [ (480, 440)
  , (736, 441)
  , (1888, 1351)
  , (3296, 1340)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_8 : ∀ a ∈ (Finset.Icc 5 5 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 7 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_8, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
