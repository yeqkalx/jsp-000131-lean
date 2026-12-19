import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `5` with elements at most `30` (chunk `1`)

Every tuple `D ⊆ {3..30}` with `5` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{5..5}` contains one of the bases of
`coverPairsW5_1`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `5`, most useful first, with their index in
`baseList`. -/
def coverPairsW5_1 : List (ℕ × ℕ) :=
  [ (104, 5)
  , (424, 245)
  , (680, 246)
  , (808, 266)
  , (1192, 227)
  , (1320, 247)
  , (1576, 267)
  , (2216, 228)
  , (2344, 248)
  , (2600, 268)
  , (4264, 229)
  , (4392, 249)
  , (8360, 230)
  , (8488, 250)
  , (4648, 269)
  , (32936, 231)
  , (16680, 251)
  , (131240, 232)
  , (3112, 146)
  , (262312, 233)
  , (524456, 234)
  , (33064, 252)
  , (2097320, 235)
  , (4194472, 236)
  , (65832, 253)
  , (5160, 147)
  , (16936, 270)
  , (8388776, 237)
  , (131368, 254)
  , (33320, 271)
  , (9256, 148)
  , (6184, 160)
  , (16777384, 238)
  , (33554600, 239)
  , (67109032, 240)
  , (134217896, 241)
  , (268435624, 242)
  , (536871080, 243)
  , (1073741992, 244)
  , (262440, 255)
  , (66088, 272)
  , (17448, 149)
  , (10280, 161)
  , (81960, 189)
  , (1065000, 192)
  , (1114280, 516)
  , (524584, 256)
  , (131624, 273)
  , (262696, 274)
  , (532520, 183)
  , (1049128, 275)
  , (2097704, 276)
  , (4194856, 277)
  , (8396840, 187)
  , (16785960, 521)
  , (12328, 171)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `5` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW5_1 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ({a, b, c, d, e} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e} →
    ∃ p ∈ coverPairsW5_1, p.1 &&& mask {a, b, c, d, e} = p.1 := by decide

end Erdos124.Paper.Small
