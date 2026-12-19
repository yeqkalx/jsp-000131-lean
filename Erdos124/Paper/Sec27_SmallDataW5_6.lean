import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `5` with elements at most `30` (chunk `6`)

Every tuple `D ⊆ {3..30}` with `5` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{5..5}` contains one of the bases of
`coverPairsW5_6`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `5`, most useful first, with their index in
`baseList`. -/
def coverPairsW5_6 : List (ℕ × ℕ) :=
  [ (240, 417)
  , (368, 418)
  , (624, 419)
  , (432, 424)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `5` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW5_6 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ({a, b, c, d, e} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e} →
    ∃ p ∈ coverPairsW5_6, p.1 &&& mask {a, b, c, d, e} = p.1 := by decide

end Erdos124.Paper.Small
