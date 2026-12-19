import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `5` with elements at most `30` (chunk `2`)

Every tuple `D ⊆ {3..30}` with `5` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..7}` contains one of the bases of
`coverPairsW5_2`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `5`, most useful first, with their index in
`baseList`. -/
def coverPairsW5_2 : List (ℕ × ℕ) :=
  [ (456, 327)
  , (712, 328)
  , (840, 345)
  , (1224, 310)
  , (2248, 311)
  , (4296, 312)
  , (1352, 329)
  , (8392, 313)
  , (2376, 330)
  , (904, 386)
  , (16584, 314)
  , (4424, 331)
  , (1416, 372)
  , (3144, 279)
  , (16968, 346)
  , (32968, 315)
  , (8520, 332)
  , (5192, 280)
  , (9800, 668)
  , (33864, 282)
  , (66120, 347)
  , (6728, 680)
  , (10312, 286)
  , (3208, 349)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `5` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW5_2 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    6 ≤ b → b ≤ 7 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ({a, b, c, d, e} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e} →
    ∃ p ∈ coverPairsW5_2, p.1 &&& mask {a, b, c, d, e} = p.1 := by decide

end Erdos124.Paper.Small
