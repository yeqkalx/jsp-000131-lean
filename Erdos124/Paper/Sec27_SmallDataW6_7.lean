import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `7`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{5..5}`, whose third element lies in `{10..13}` contains one of the bases of
`coverPairsW6_7`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_7 : List (ℕ × ℕ) :=
  [ (3112, 146)
  , (5160, 147)
  , (6184, 160)
  , (9256, 148)
  , (10280, 161)
  , (12328, 171)
  , (17448, 149)
  , (18472, 162)
  , (33832, 150)
  , (20520, 172)
  , (34856, 163)
  , (66600, 151)
  , (132136, 152)
  , (36904, 173)
  , (67624, 164)
  , (73768, 180)
  , (263208, 153)
  , (133160, 165)
  , (69672, 174)
  , (139304, 181)
  , (525352, 154)
  , (270376, 182)
  , (135208, 175)
  , (532520, 183)
  , (526376, 166)
  , (1049640, 155)
  , (1056808, 184)
  , (1050664, 167)
  , (2105384, 185)
  , (266280, 176)
  , (57384, 489)
  , (4202536, 186)
  , (2359336, 209)
  , (8390696, 168)
  , (8389672, 156)
  , (6291496, 219)
  , (8396840, 187)
  , (67141672, 198)
  , (268443688, 188)
  , (1073774632, 200)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_7 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    10 ≤ c → c ≤ 13 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_7, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
