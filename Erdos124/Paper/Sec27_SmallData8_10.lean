import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `10`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{7..14}` contains one of the bases of
`coverPairs8_10`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_10 : List (ℕ × ℕ) :=
  [ (912, 438)
  , (1424, 437)
  , (2704, 439)
  , (3856, 1335)
  , (6544, 1324)
  , (5776, 1331)
  , (10640, 1325)
  , (5904, 1336)
  , (9872, 1332)
  , (7312, 1322)
  , (12688, 1327)
  , (18832, 1326)
  , (14608, 1334)
  , (49808, 1333)
  , (20880, 1328)
  , (58384, 1112)
  , (148240, 1337)
  , (86544, 1338)
  , (229776, 1476)
  , (214160, 1474)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_10 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    7 ≤ b → b ≤ 14 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_10, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
