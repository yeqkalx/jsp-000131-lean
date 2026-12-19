import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `3`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..7}` contains one of the bases of
`coverPairs7_3`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_3 : List (ℕ × ℕ) :=
  [ (456, 327)
  , (712, 328)
  , (840, 345)
  , (904, 386)
  , (1224, 310)
  , (1352, 329)
  , (16968, 346)
  , (1416, 372)
  , (1049224, 387)
  , (3208, 349)
  , (3144, 279)
  , (2248, 311)
  , (2376, 330)
  , (66120, 347)
  , (2440, 373)
  , (5256, 350)
  , (6280, 358)
  , (5192, 280)
  , (10312, 286)
  , (4296, 312)
  , (4424, 331)
  , (131656, 348)
  , (4488, 374)
  , (9352, 351)
  , (10376, 359)
  , (12360, 290)
  , (540808, 368)
  , (8392, 313)
  , (8520, 332)
  , (17480, 281)
  , (18504, 287)
  , (8584, 375)
  , (17544, 352)
  , (18568, 360)
  , (33864, 282)
  , (34888, 288)
  , (16584, 314)
  , (16712, 333)
  , (20552, 291)
  , (73800, 294)
  , (65928, 376)
  , (557192, 369)
  , (33928, 353)
  , (67720, 361)
  , (1081480, 370)
  , (12936, 857)
  , (32968, 315)
  , (33096, 334)
  , (66632, 283)
  , (67656, 289)
  , (69704, 292)
  , (139336, 295)
  , (49224, 299)
  , (131464, 377)
  , (28808, 755)
  , (532552, 296)
  , (135240, 293)
  , (66696, 354)
  , (133256, 362)
  , (21128, 858)
  , (25224, 867)
  , (77960, 757)
  , (65736, 316)
  , (65864, 335)
  , (263240, 285)
  , (132168, 284)
  , (147528, 300)
  , (262536, 378)
  , (6728, 680)
  , (528968, 691)
  , (1114184, 305)
  , (37512, 859)
  , (70280, 860)
  , (41608, 868)
  , (74376, 869)
  , (49800, 876)
  , (45192, 756)
  , (143496, 758)
  , (53384, 764)
  , (86152, 765)
  , (57480, 783)
  , (90248, 784)
  , (1056840, 297)
  , (132232, 355)
  , (264328, 363)
  , (131272, 317)
  , (131400, 336)
  , (264776, 681)
  , (1053256, 692)
  , (557640, 707)
  , (268360, 552)
  , (395336, 562)
  , (561224, 583)
  , (278600, 301)
  , (229448, 625)
  , (1048968, 379)
  , (135816, 861)
  , (139912, 870)
  , (82568, 877)
  , (98952, 883)
  , (197256, 886)
  , (274568, 759)
  , (151688, 766)
  , (102536, 770)
  , (200840, 773)
  , (204936, 793)
  , (311432, 802)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_3 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 7 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_3, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
