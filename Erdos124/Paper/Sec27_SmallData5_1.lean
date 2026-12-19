import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `5` with elements at most `20` (chunk `1`)

Every tuple `D ⊆ {3..20}` with `5` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..5}` contains one of the bases of
`coverPairs5_1`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `5`, most useful first, with their index in
`baseList`. -/
def coverPairs5_1 : List (ℕ × ℕ) :=
  [ (240, 417)
  , (368, 418)
  , (624, 419)
  , (432, 424)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `5` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok5_1 : ∀ a ∈ (Finset.Icc 4 5 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ({a, b, c, d, e} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e} →
    ∃ p ∈ coverPairs5_1, p.1 &&& mask {a, b, c, d, e} = p.1 := by decide

end Erdos124.Paper.Small
