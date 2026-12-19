import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `4` with elements at most `30` (chunk `6`)

Every tuple `D ⊆ {3..30}` with `4` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{14..27}` contains one of the bases of
`coverPairsW4_6`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `4`, most useful first, with their index in
`baseList`. -/
def coverPairsW4_6 : List (ℕ × ℕ) :=
  []

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `4` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW4_6 : ∀ a ∈ (Finset.Icc 14 27 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ({a, b, c, d} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d} →
    ∃ p ∈ coverPairsW4_6, p.1 &&& mask {a, b, c, d} = p.1 := by decide

end Erdos124.Paper.Small
