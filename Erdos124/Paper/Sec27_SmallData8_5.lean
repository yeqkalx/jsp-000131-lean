import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `5`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..6}` contains one of the bases of
`coverPairs8_5`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_5 : List (ℕ × ℕ) :=
  [ (456, 327)
  , (712, 328)
  , (840, 345)
  , (1224, 310)
  , (1352, 329)
  , (16968, 346)
  , (3144, 279)
  , (2248, 311)
  , (2376, 330)
  , (66120, 347)
  , (5192, 280)
  , (10312, 286)
  , (4296, 312)
  , (4424, 331)
  , (131656, 348)
  , (12360, 290)
  , (8392, 313)
  , (8520, 332)
  , (17480, 281)
  , (18504, 287)
  , (33864, 282)
  , (34888, 288)
  , (16584, 314)
  , (16712, 333)
  , (20552, 291)
  , (73800, 294)
  , (32968, 315)
  , (33096, 334)
  , (66632, 283)
  , (67656, 289)
  , (69704, 292)
  , (139336, 295)
  , (49224, 299)
  , (532552, 296)
  , (135240, 293)
  , (65736, 316)
  , (65864, 335)
  , (263240, 285)
  , (6728, 680)
  , (528968, 691)
  , (132168, 284)
  , (147528, 300)
  , (1114184, 305)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_5 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 6 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_5, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
