import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `2`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{5..5}` contains one of the bases of
`coverPairs7_2`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_2 : List (ℕ × ℕ) :=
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
  , (3112, 146)
  , (4264, 229)
  , (4392, 249)
  , (4648, 269)
  , (5160, 147)
  , (6184, 160)
  , (8360, 230)
  , (8488, 250)
  , (16936, 270)
  , (9256, 148)
  , (10280, 161)
  , (12328, 171)
  , (32936, 231)
  , (16680, 251)
  , (33320, 271)
  , (17448, 149)
  , (18472, 162)
  , (20520, 172)
  , (73768, 180)
  , (131240, 232)
  , (33064, 252)
  , (66088, 272)
  , (33832, 150)
  , (34856, 163)
  , (36904, 173)
  , (139304, 181)
  , (81960, 189)
  , (262312, 233)
  , (65832, 253)
  , (131624, 273)
  , (66600, 151)
  , (67624, 164)
  , (69672, 174)
  , (270376, 182)
  , (147496, 190)
  , (98344, 193)
  , (524456, 234)
  , (131368, 254)
  , (262696, 274)
  , (132136, 152)
  , (133160, 165)
  , (135208, 175)
  , (532520, 183)
  , (278568, 191)
  , (163880, 194)
  , (393256, 204)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_2 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_2, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
