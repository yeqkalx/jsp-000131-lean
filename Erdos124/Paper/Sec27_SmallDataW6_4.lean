import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `4`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{4..4}`, whose third element lies in `{14..27}` contains one of the bases of
`coverPairsW6_4`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_4 : List (ℕ × ℕ) :=
  [ (49176, 50)
  , (540696, 51)
  , (98328, 60)
  , (196632, 69)
  , (2113560, 52)
  , (163864, 61)
  , (327704, 70)
  , (393240, 76)
  , (4210712, 53)
  , (294936, 62)
  , (1114136, 71)
  , (1310744, 83)
  , (8405016, 54)
  , (557080, 63)
  , (655384, 77)
  , (6291480, 99)
  , (1179672, 78)
  , (2621464, 89)
  , (16793624, 55)
  , (1081368, 64)
  , (33619992, 72)
  , (33816600, 84)
  , (1572888, 88)
  , (33570840, 56)
  , (33587224, 65)
  , (134283288, 73)
  , (4718616, 90)
  , (33685528, 79)
  , (268697624, 85)
  , (10485784, 100)
  , (68157464, 95)
  , (12582936, 107)
  , (536936472, 74)
  , (67125272, 57)
  , (537133080, 86)
  , (67141656, 66)
  , (268566552, 80)
  , (8912920, 91)
  , (537002008, 81)
  , (269484056, 96)
  , (134234136, 58)
  , (268468248, 67)
  , (1073807384, 75)
  , (1074003992, 87)
  , (18874392, 101)
  , (537919512, 97)
  , (20971544, 108)
  , (268451864, 59)
  , (536903704, 68)
  , (1073872920, 82)
  , (34078744, 92)
  , (1074790424, 98)
  , (25165848, 114)
  , (67633176, 93)
  , (150994968, 120)
  , (268959768, 94)
  , (136314904, 103)
  , (138412056, 110)
  , (75497496, 115)
  , (83886104, 119)
  , (35651608, 102)
  , (142606360, 116)
  , (37748760, 109)
  , (270532632, 104)
  , (272629784, 111)
  , (553648152, 122)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_4 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    4 ≤ b → b ≤ 4 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    14 ≤ c → c ≤ 27 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_4, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
