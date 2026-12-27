# Independent review of the radiation partial and the response-carrier notes (Claude, 27 December 2026)

Reviewed: sealed partial `CR-chatgpt-d885a546ed604ed0be1469024fc4caec` / `d0ee84e6b1394dbe891c560f0403d5f5`, manifest `24156e6e028db2f3a05a7f631ee8e433fb20222b90a4157673e2f683c56d99b6`, on main `050ba230`; notes CARRIERS, UNMARKED and EDGE_ECHO at `830a9cc9` (evidence branch, not on main). Sole proof author: chatgpt. All eleven modules, both reports and all four calculation scripts were read. No author script was executed.

## Result
| Part | Verdict |
|---|---|
| Eleven native modules | Confirmed as an isolated partial. No defect found. |
| Finite tables in CARRIERS and UNMARKED | Confirmed by an own model. |
| EDGE_ECHO identities and numbers | Confirmed; the stock lemmas say what is used. |
| Reading of the eight-dimensional algebra | Correct, but the number three is an input. See finding 1. |
| Reuse search | One relevant stock group is missing. See finding 2. |

The state stays `partial`. The workflow has no positive decision for a partial attempt, so no catalogue event is written. This is not an acceptance and not an integration check.

## Executed
- Manifest, sealing event and tree agree; 63/63 source pins match at the base `db8e1a05`.
- Own isolated replay, Lean 4.35.0, warnings as errors: 11/11 modules build, 11/11 pass `leanchecker`.
- Axioms: 845 constants, only `propext` and `Quot.sound`. All 115 listed endpoints exist (80 theorems, 35 definitions); one further public constant is an automatic equation lemma.
- Exact own calculations: packet weight, pairing and increment (100 cases); funded tail, area ratio, affine and skipped clocks and spread (200 rational amplitudes); null and pair identity (symbolic); echo law and residual (arity 2 to 9); 19/27, 361/729, 6859/19683.
- Matched loops: Lie and derived dimensions 1/0, 4/3, 9/8; group orders 6, 24, 54; centre 1, 1, 3; 36/108/72 of 216 choices; commutant of dimension two on the six-dimensional space.

Not done: the cited papers were not opened. The minors and the Killing determinant were not recomputed; compactness follows without them, since all generators are real skew matrices.

## Finding 1: a general loop law, and what it says about SU(3)
Put N blocks of n siblings on a closed loop with perfect matchings and total holonomy h. Decompose by the characters of h. In all 14 tested cases (N = 3, 4, 5) the derived algebra is a direct sum with one summand per distinct character value:

| Character value of h | Summand |
|---|---|
| 1 | so(N-1), no contribution for N = 3 |
| -1 | so(N) |
| each non-real conjugate pair | su(N) |

So three labels per block are not needed for su(3): four labels give su(3)+so(3), dimension 11; five give su(3)+su(3), dimension 16. Four blocks with a three-cycle give su(4)+so(3), dimension 18. **The three in su(3) is the chosen number of blocks on the loop. The holonomy only decides between real and complex.** CARRIERS says that neither arity nine nor m = 3 is selected; this makes the statement precise for the matching protocol itself. It should stand next to the eight-dimensional result, because that result alone could suggest that three is singled out.

Status: exact in the listed cases (ranks modulo two primes, equal; per-character dimensions confirmed numerically). The general statement is a conjecture with a clear proof route: for a character value other than 1 the N link vectors are linearly independent with nonzero neighbouring overlaps; the closed product of overlaps is the only phase that cannot be removed.

## Finding 2: existing stock not used
`Phase3_0062.LineHolonomy` (`p3blBargmann`, phase invariance, loop read and loop energy), `LineHolonomyWitness`, `Phase3_0063.GeneratedTriangle` and `Phase3_0064.ShiftHolonomy` already contain the native three-line loop invariant. None is named in the notes, the pins or CONTEXT. For three blocks this invariant separates the cases directly: -1/8 for trivial holonomy, +1/8 for the sign, (1 ± i√3)/16 for a three-cycle. That is a shorter and measurable native target than a Lie closure. The generated stock triangle has invariant (1+i)/4. Whether it can play a role here is open; it uses a different carrier.

## Suggested next formal steps
1. State the loop invariant of three matched responses with `p3blBargmann` and prove the three values above.
2. Prove the split real or complex from that invariant, for a general number N of blocks if possible.
3. Prove `P U_M S = S[(1-a)I + aM]` and the residual identity. All stock lemmas for it are registered.
4. Register these as own tasks, separate from the photon obligation `CR-chatgpt-0b25114c288743cb8e069f09fec94356`.

## Limits that the author states and that I confirm
No physical photon, Planck law, rest mass, electron, gluon or continuous SU(3) dynamics is shown. The generated reflection groups are finite. `PhasePackets.mass` is a sum of squares, not a mass. The nonzero square of the summed current holds for any two non-parallel null vectors and measures no particle mass. The selection of matchings by an autonomous update is open.
