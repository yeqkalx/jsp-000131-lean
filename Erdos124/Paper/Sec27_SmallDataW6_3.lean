import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `3`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{4..4}`, whose third element lies in `{10..13}` contains one of the bases of
`coverPairsW6_3`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_3 : List (ℕ × ℕ) :=
  [ (2072, 0)
  , (5144, 10)
  , (9240, 11)
  , (12312, 28)
  , (17432, 12)
  , (20504, 29)
  , (40984, 40)
  , (33816, 13)
  , (36888, 30)
  , (73752, 41)
  , (66584, 14)
  , (528408, 31)
  , (139288, 42)
  , (132120, 15)
  , (2101272, 32)
  , (270360, 43)
  , (263192, 16)
  , (4198424, 33)
  , (532504, 44)
  , (525336, 17)
  , (8392728, 34)
  , (1056792, 45)
  , (1049624, 18)
  , (16781336, 35)
  , (33562648, 46)
  , (33555480, 19)
  , (33558552, 36)
  , (67117080, 47)
  , (67109912, 20)
  , (67112984, 37)
  , (536879128, 48)
  , (134218776, 21)
  , (134221848, 38)
  , (1073750040, 49)
  , (536871960, 22)
  , (268439576, 39)
  , (1073742872, 23)
  , (6291480, 99)
  , (10485784, 100)
  , (12582936, 107)
  , (2113560, 52)
  , (196632, 69)
  , (4210712, 53)
  , (18874392, 101)
  , (20971544, 108)
  , (25165848, 114)
  , (327704, 70)
  , (393240, 76)
  , (8405016, 54)
  , (1114136, 71)
  , (1179672, 78)
  , (1310744, 83)
  , (16793624, 55)
  , (536936472, 74)
  , (537002008, 81)
  , (537133080, 86)
  , (537919512, 97)
  , (134234136, 58)
  , (136314904, 103)
  , (138412056, 110)
  , (142606360, 116)
  , (150994968, 120)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_3 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    4 ≤ b → b ≤ 4 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    10 ≤ c → c ≤ 13 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_3, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
