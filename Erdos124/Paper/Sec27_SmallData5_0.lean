import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `5` with elements at most `20` (chunk `0`)

Every tuple `D ⊆ {3..20}` with `5` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}` contains one of the bases of
`coverPairs5_0`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `5`, most useful first, with their index in
`baseList`. -/
def coverPairs5_0 : List (ℕ × ℕ) :=
  [ (56, 1)
  , (88, 2)
  , (104, 5)
  , (152, 3)
  , (280, 4)
  , (2072, 0)
  , (424, 245)
  , (456, 327)
  , (680, 246)
  , (808, 266)
  , (712, 328)
  , (840, 345)
  , (1192, 227)
  , (1320, 247)
  , (1576, 267)
  , (1224, 310)
  , (1352, 329)
  , (1560, 126)
  , (2216, 228)
  , (2344, 248)
  , (2600, 268)
  , (3112, 146)
  , (2248, 311)
  , (4632, 128)
  , (5144, 10)
  , (4264, 229)
  , (4392, 249)
  , (4648, 269)
  , (5160, 147)
  , (4296, 312)
  , (8728, 129)
  , (9240, 11)
  , (12312, 28)
  , (8360, 230)
  , (8488, 250)
  , (16936, 270)
  , (8392, 313)
  , (2376, 330)
  , (904, 386)
  , (16920, 130)
  , (17432, 12)
  , (20504, 29)
  , (40984, 40)
  , (32936, 231)
  , (16680, 251)
  , (33304, 131)
  , (33816, 13)
  , (36888, 30)
  , (196632, 69)
  , (73752, 41)
  , (49176, 50)
  , (131240, 232)
  , (33064, 252)
  , (33320, 271)
  , (9256, 148)
  , (6184, 160)
  , (66072, 132)
  , (66584, 14)
  , (327704, 70)
  , (528408, 31)
  , (393240, 76)
  , (139288, 42)
  , (540696, 51)
  , (98328, 60)
  , (262312, 233)
  , (65832, 253)
  , (16584, 314)
  , (131608, 133)
  , (132120, 15)
  , (1114136, 71)
  , (270360, 43)
  , (163864, 61)
  , (524456, 234)
  , (131368, 254)
  , (4424, 331)
  , (1416, 372)
  , (262680, 134)
  , (263192, 16)
  , (1179672, 78)
  , (1310744, 83)
  , (532504, 44)
  , (294936, 62)
  , (262440, 255)
  , (66088, 272)
  , (17448, 149)
  , (10280, 161)
  , (3144, 279)
  , (16968, 346)
  , (524824, 135)
  , (525336, 17)
  , (1056792, 45)
  , (557080, 63)
  , (655384, 77)
  , (81960, 189)
  , (1065000, 192)
  , (1114280, 516)
  , (524584, 256)
  , (131624, 273)
  , (262696, 274)
  , (532520, 183)
  , (1049128, 275)
  , (12328, 171)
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
/-- Every tuple of size `5` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok5_0 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ({a, b, c, d, e} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e} →
    ∃ p ∈ coverPairs5_0, p.1 &&& mask {a, b, c, d, e} = p.1 := by decide

end Erdos124.Paper.Small
