import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `20` (chunk `2`)

Every tuple `D ⊆ {3..20}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{5..9}` contains one of the bases of
`coverPairs6_2`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairs6_2 : List (ℕ × ℕ) :=
  [ (240, 417)
  , (368, 418)
  , (432, 424)
  , (624, 419)
  , (1136, 404)
  , (688, 425)
  , (2160, 405)
  , (464, 433)
  , (1200, 420)
  , (4208, 406)
  , (1328, 426)
  , (2608, 427)
  , (720, 434)
  , (8304, 407)
  , (6320, 1150)
  , (4656, 428)
  , (8752, 429)
  , (10416, 1151)
  , (12464, 1158)
  , (2256, 430)
  , (2384, 435)
  , (1872, 1304)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok6_2 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    5 ≤ b → b ≤ 9 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairs6_2, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
