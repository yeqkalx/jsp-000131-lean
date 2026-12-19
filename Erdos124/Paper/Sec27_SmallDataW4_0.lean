import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `4` with elements at most `30` (chunk `0`)

Every tuple `D ⊆ {3..30}` with `4` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}` contains one of the bases of
`coverPairsW4_0`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `4`, most useful first, with their index in
`baseList`. -/
def coverPairsW4_0 : List (ℕ × ℕ) :=
  [ (56, 1)
  , (88, 2)
  , (152, 3)
  , (280, 4)
  , (104, 5)
  , (2072, 0)
  , (1560, 126)
  , (4632, 128)
  , (8728, 129)
  , (16920, 130)
  , (33304, 131)
  , (66072, 132)
  , (131608, 133)
  , (262680, 134)
  , (524824, 135)
  , (1049112, 136)
  , (2097688, 137)
  , (4194840, 138)
  , (8389144, 139)
  , (16777752, 140)
  , (5144, 10)
  , (9240, 11)
  , (17432, 12)
  , (33816, 13)
  , (66584, 14)
  , (132120, 15)
  , (263192, 16)
  , (12312, 28)
  , (20504, 29)
  , (424, 245)
  , (680, 246)
  , (1192, 227)
  , (2216, 228)
  , (4264, 229)
  , (808, 266)
  , (1320, 247)
  , (456, 327)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `4` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW4_0 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ({a, b, c, d} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d} →
    ∃ p ∈ coverPairsW4_0, p.1 &&& mask {a, b, c, d} = p.1 := by decide

end Erdos124.Paper.Small
