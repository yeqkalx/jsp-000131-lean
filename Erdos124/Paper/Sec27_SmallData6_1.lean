import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `20` (chunk `1`)

Every tuple `D ⊆ {3..20}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..16}` contains one of the bases of
`coverPairs6_1`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairs6_1 : List (ℕ × ℕ) :=
  [ (456, 327)
  , (712, 328)
  , (840, 345)
  , (904, 386)
  , (1224, 310)
  , (1352, 329)
  , (16968, 346)
  , (1416, 372)
  , (3144, 279)
  , (2248, 311)
  , (2376, 330)
  , (2440, 373)
  , (3208, 349)
  , (66120, 347)
  , (5192, 280)
  , (2824, 399)
  , (10312, 286)
  , (4296, 312)
  , (4424, 331)
  , (4488, 374)
  , (131656, 348)
  , (8392, 313)
  , (8520, 332)
  , (8584, 375)
  , (1049224, 387)
  , (5256, 350)
  , (17480, 281)
  , (16584, 314)
  , (16712, 333)
  , (12360, 290)
  , (33864, 282)
  , (4872, 400)
  , (6280, 358)
  , (18504, 287)
  , (32968, 315)
  , (33096, 334)
  , (3336, 388)
  , (34888, 288)
  , (65928, 376)
  , (9352, 351)
  , (8968, 401)
  , (65736, 316)
  , (65864, 335)
  , (10376, 359)
  , (12936, 857)
  , (17672, 391)
  , (263240, 285)
  , (532552, 296)
  , (131464, 377)
  , (17544, 352)
  , (18568, 360)
  , (34056, 392)
  , (66632, 283)
  , (67656, 289)
  , (33928, 353)
  , (67720, 361)
  , (21128, 858)
  , (25224, 867)
  , (131272, 317)
  , (131400, 336)
  , (1056840, 297)
  , (6728, 680)
  , (528968, 691)
  , (132168, 284)
  , (135240, 293)
  , (540808, 368)
  , (66696, 354)
  , (133256, 362)
  , (37512, 859)
  , (70280, 860)
  , (41608, 868)
  , (66824, 393)
  , (264776, 681)
  , (1053256, 692)
  , (557640, 707)
  , (268360, 552)
  , (20552, 291)
  , (132232, 355)
  , (264328, 363)
  , (557192, 369)
  , (49800, 876)
  , (262344, 318)
  , (1048904, 337)
  , (525896, 669)
  , (526920, 682)
  , (41544, 699)
  , (1081928, 708)
  , (262536, 378)
  , (1048968, 379)
  , (263816, 840)
  , (526472, 364)
  , (135816, 861)
  , (74376, 869)
  , (5384, 389)
  , (7688, 1027)
  , (19464, 6)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok6_1 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 16 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairs6_1, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
