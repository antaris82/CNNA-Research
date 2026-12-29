# Paper A · Verification record

English editorial revision of [ea92ffe21dfcae811c7cb44f69da6bea43f00f00](https://github.com/antaris82/CNNA-Research/commit/ea92ffe21dfcae811c7cb44f69da6bea43f00f00) · 29 December 2026  
Editor Jan Seeck · Manuscript revision and source checks by ChatGPT

## 1. What the reviews establish

[Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8176424493) and [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177824293) checked Theorems 7 and 8 against the same manuscript. Claude documented a [separate review](https://github.com/antaris82/CNNA-Research/blob/aa74a4dac917c81856f7ed1b31a359d0d00ae501/evidence/claude/cnna-paper-a-why-ea92ffe2/PRUEFUNG_A.md) before reading Dot's findings and [then endorsed all three clarifications](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177828017). Claude disclosed prior contributions to some cited results. These are internal technical reviews of the parent revision. Neither reviewer has certified the edited text here.

| Place | Change | Check |
|---|---|---|
| §1, p. 2 | State the choice of packet phase when asking why the two calculations give 7/16. | [Sector step](proof/PaperA_Handedness.lean#L85-L93) and [path bridge](proof/PaperA_Handedness.lean#L156-L175) |
| §7.4, p. 24 | Separate the sum of two coordinate readings from the total packet energy. | [Slot size](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0255/CR20b40093BlindCircular.lean#L32-L59), [energy of a packet](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0254/CR53d36368PhasePackets.lean#L103-L116) |
| §8.4, p. 27 | Identify the product of signs that the ordered coordinate taps measure. | [Levels](proof/PaperA_Handedness.lean#L41-L64), [resolution criterion](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0255/CR20b40093RealAnalyzer.lean#L146-L169) |
| §C.2, p. 39 | Bind the reviews to the versions they examined. | The three GitHub comments above |
| §C.3, p. 40 | Identify the common phase with Paper E. Paper A computes the two analyser levels using its own packet. | [Smallest case](proof/PaperA_Handedness.lean#L194-L203), [phase coordinates](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L203-L242) |

## 2. Source checks

**Theorem 7.** Fix the gauge, ports and channel step. The [Lorentz map](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0251/CR270e0dabNullScreen.lean#L313-L337) depends on the future null direction and is chosen before the screen state. For every state the [initial preparation](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0251/CR270e0dabHaarFlight.lean#L97-L122) has empty outputs at every slot and the prescribed energy. The [shift induction](proof/PaperA_Transport.lean#L17-L41) gives a single initial vector that works for every $n$. After $n+1$ steps slot $n$ displays the requested vector. The statement has no duration or laboratory distance parameter.

**Theorem 8.** For $2\le q<r$ the [path data](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R252_GENERAL_COMPLEX_SUPPORT/R252_PathSupport.lean#L19-L30) require a first child and a remaining word. This excludes the empty path. A [change of gauge](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_II/RESEARCH_R252_GENERAL_COMPLEX_SUPPORT/R252_RebaseSupport.lean#L46-L60) preserves the scalar data. The [oriented path](proof/PaperA_Handedness.lean#L177-L192) fixes the nonnegative square root in $s=2\sqrt{\lambda(1-\lambda)}$. The contrast is nonzero for the ordered coordinate taps on these paths.

The [adjacent slots](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0255/CR20b40093RealAnalyzer.lean#L123-L131) have exponents $n+1$ and $n$, in increasing slot order. Consequently $\Delta I(u,v)=s\det(u,v)$. A zero imaginary part or collinear rows give zero contrast. For $u=e_1$, $v=e_2$ and $z=(c,s)$ the single reading is

$$
2I_\varepsilon-1=\varepsilon s.
$$

Flipping both signs preserves this reading. With either sign specified, the other is distinguishable for $s\ne0$. The density is [invariant under phase conjugation](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/PHASE_III/Phase3_0254/CR53d36368TimeDensity.lean#L135-L138). In (7.15) the higher slot is read first, so [the real determinant](proof/PaperA_Handedness.lean#L66-L73) has the opposite sign, $4\det(a,b)=-\varepsilon s$.

**Normalization.** The preparatory pair has squared size $1/2$. Phase multiplication preserves it. A packet with $N$ occupied slots thus has energy $N/2$. The sum $I_++I_-=1$ uses the two coordinate rows on different inputs with that slot amplitude. Only a packet of length two has unit total energy in this family.

**Scope and numbering.** The coordinate identity (7.11) and the [arbitrary-row identity (7.12)](proof/PaperA_Handedness.lean#L222-L243) hold on the commutator image. The review's reference to (7.13) for this operator identity is a numbering slip. Equation (7.13) gives the scalar example $(q,r,k)=(2,3,1)$, with $\lambda=1/8$, $c=-3/4$, $s=\sqrt7/4$ and $I_\pm=1/2\pm\sqrt7/8$. The [return identity (7.14)](proof/PaperA_Handedness.lean#L249-L270) is evaluated on the path line. It gives $1/8-9/16=-7/16$ in this example. The signed contrast and the return comparison share a scalar. The contrast alone does not reconstruct the full commutator.

**Paper E.** See [R2, §§1–3 and H.6](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/Paper_E_Prototype_R2.pdf). Its two arms use one input. A dose is additive and quadratic. A mark counts an integer increment. A click records an observed response within a specified window. Theorem 8 assumes the phase coupling and supplies no detector law.

## 3. Evidence and limits

The [native source pin](https://github.com/antaris82/CNNA-Research/tree/a289477c3bd955d13f2642bae9fb41fff3df646c) uses Lean 4.35.0. All nine supplementary modules and the sources used by the replay are unchanged. The kernel and axiom logs in this package come from the parent revision. The following counts are the actual target lists used for those runs.

| Coverage | Modules | Declarations | None | propext only | Quot.sound only | Both |
|---|---:|---:|---:|---:|---:|---:|
| Native list, 344 ranges | 197 | 769 | 133 | 25 | 110 | 501 |
| Supplements, 43 ranges | 9 | 75 | 1 | 1 | 11 | 62 |
| Full list checked by the author and Dot | 206 | 844 | 134 | 26 | 121 | 563 |
| Claude's subset, native list plus the two new modules | 199 | 800 | 133 | 25 | 113 | 529 |

The last row overlaps the preceding rows. The [31 new profiles](audit/NewAxioms.log) account for the difference between 769 and 800. The other seven supplements account for the remaining 44 declarations. Dot reported a replay of every target and a partial reuse of the compiled dependency closure. Claude reported a replay of 197 native modules and both new modules. The earlier kernel replay includes the phase packet module. The newly linked theorem <code>mass_packet</code> at lines 103–116 was checked in source for this revision and lies outside the 344 individual native probe ranges. Its name is not counted among the 844 profiles.

**Checks on this revision.** The [source comparison](audit/source-comparison.tsv) covers eleven pinned native files and both supplements for Theorems 7 and 8. The [exact calculations](check_readouts.js) use integer arithmetic for 5,000 tap evaluations, 128 packets and 195 sector triples. They include blind cases, both phase directions, the return sign and the smallest case. They are finite tests. See [the results](audit/edition-check.txt).

The execution host was unavailable for this revision. No fresh Lean, Lake, XeLaTeX or PyMuPDF run is claimed. The five passages were set directly in the existing PDF using its embedded fonts, and the same edits were applied to the TeX source. The changed text and formula glyphs were read back, rendered for visual inspection and checked against the TeX. Page destinations and link annotations were checked in the PDF. The unchanged page map in <code>audit/paper.aux</code> comes from the parent typesetting. A future XeLaTeX build can wrap lines differently.

## 4. Reproduction

Unpack the complete archive. In its root directory, check the manifest before building. Use Lean and Lake 4.35.0, GNU coreutils, Bash, Python 3 with PyMuPDF, and Node.js for the extra arithmetic check.

    sha256sum -c SHA256SUMS
    python3 verify.py
    python3 check_paper.py .
    node check_readouts.js
    bash replay.sh
    bash history.sh

The first Python command compares the archived logs. The shell replay builds the pinned subset and rechecks the kernel and axiom lists. To typeset a separate copy with the nine modules attached, use XeLaTeX with Latin Modern, Unicode Math and the packages named in the preamble.

    mkdir -p rebuilt
    xelatex -no-shell-escape -halt-on-error -output-directory=rebuilt CNNA_Paper_A_EN.tex
    xelatex -no-shell-escape -halt-on-error -output-directory=rebuilt CNNA_Paper_A_EN.tex
    python3 attach.py rebuilt/CNNA_Paper_A_EN.pdf rebuilt/with-proofs.pdf

Use [the equation index](EquationIndex.tsv) to follow individual formulas and [the anchor list](Anchors.tsv) for the other source links. Checks of the original TeX run remain available in [the parent directory](https://github.com/antaris82/CNNA-Research/tree/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63).
