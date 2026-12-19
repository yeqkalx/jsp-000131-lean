import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `9`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..6}`, whose third element lies in `{7..8}` contains one of the bases of
`coverPairsW6_9`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_9 : List (ℕ × ℕ) :=
  [ (456, 327)
  , (712, 328)
  , (840, 345)
  , (1224, 310)
  , (1352, 329)
  , (2248, 311)
  , (2376, 330)
  , (4296, 312)
  , (4424, 331)
  , (8392, 313)
  , (8520, 332)
  , (16584, 314)
  , (32968, 315)
  , (16712, 333)
  , (65736, 316)
  , (131272, 317)
  , (33096, 334)
  , (262344, 318)
  , (65864, 335)
  , (524488, 319)
  , (1048776, 320)
  , (131400, 336)
  , (2097352, 321)
  , (1048904, 337)
  , (4194504, 322)
  , (2097480, 338)
  , (4194632, 339)
  , (8388936, 340)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_9 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    6 ≤ b → b ≤ 6 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    7 ≤ c → c ≤ 8 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_9, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
