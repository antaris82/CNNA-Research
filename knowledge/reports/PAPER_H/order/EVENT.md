# Does construction order choose one record?

The source pin is `2361ca5bdaed15169aca0bb09370219620d48826`. All native file locators below are relative to `PHASE_III/`. The unsealed draft [EventOrderDraft.lean](EventOrderDraft.lean) checks the two-write experiment. The refinement classification and counting test are analytical.

## The two actual writes

Use a binary lateral site and the real named completion. The native writer in `Phase3_0184/GenesisDRPProtectedBridge.lean`, lines 33–53, 221–223 and 258–277, nests the false-lane swap inside the true-lane swap. Thus **the specified factorization has a first factor**. Its evaluation as a function does not by itself require a detector reading between the factors.

Let $u_b$ be the two source packets at age zero and $v_b$ the corresponding register packets, $b=0,1$. They have squared norm two and are mutually orthogonal. See also `Phase3_0184/GenesisDRPSharpPackets.lean`, lines 36–51 and 115–135. Write $d_b=u_b-v_b$ and $B$ for the energy pairing. The native factors are

$$
S_b x=x-\tfrac12 B(d_b,x)d_b.
$$

Since $B(d_0,d_1)=0$, the full writer $S_1 S_0=S_0 S_1$ on **every** input (`writer_commutes`). Also $P_b S_{1-b}=P_b$ for register cut $P_b$ (`other_write_invisible`). The actual bank $[a+d,a-d]$ prepares $a u_0+d u_1$, initially dark on both registers. The following readings are squared norms.

| Resolved operation | Register 0 | Register 1 |
|---|---:|---:|
| Initial bank | 0 | 0 |
| First factor in the specified order | $2a^2$ | 0 |
| First factor in the reversed order | 0 | $2d^2$ |
| Both factors in either order | $2a^2$ | $2d^2$ |
| After any positive number of complete protected rounds | $2a^2$ | $2d^2$ |

See `bank_dark`, `intermediate_energies`, `balanced_first_then_both`, and the integrated `ff_drp_forever_fixed_energy` at lines 455–463 of the protected bridge. Reversing the inner factors leaves the complete round identical. In particular for $a=d=1$ the input bank $[2,0]$ has an exclusive **intermediate read**. After the other write, both readings equal two forever. The unwritten amplitude at the first step remains in the source packet. Reading that first step does not demonstrate that the mechanism prevents the next write.

The order is recoverable from a resolved history on this input. No function of the completed vector can correctly report both first labels under both serializations (`no_endpoint_first_label`). This counterchoice tests what information survives passage from a word to its operator. It does not assert that the reversed word was the original construction. If an intermediate reading is physical, a trace or a retained consequence of the intermediate operation must be included among the observables.

## Which order survives refinement?

In the writer, register 0 uses child indices 2 and 3, register 1 uses 4 and 5. Their ranks remain distinct under the index-preserving alphabet inclusions. The outgoing child labels enter the growing alphabet at sizes 3 and 5. Yet both **specified full register cuts** use branching degree six. Each is a single-child deep cut of degree six by `Phase3_0172/GenesisBilateralBuffer.lean`, lines 306–327. A same-parent stage enclosing either full cut must have degree at least six and at six encloses both. This follows directly from `OmegaHaarAnchorLE` in `Interfaces/LocalGlobalBridge/Rootless_Global/G537HaarAnchoredStageOrder.lean`, lines 10–20 from the repository root. Earlier admission of a letter therefore does not imply earlier availability of that whole register by stage inclusion. This comparison makes no claim that all partial lower-arity responses are dark.

For a resolved order-preserving refinement, replace each write by a contiguous block with the same product. If the blocks have no cross-lane effect at every intermediate stage, the first block ends with a positive reading for its lane, and both registers start dark, that lane is still the first observed nonzero one, provided the block endpoint is sampled. Factor products alone do not ensure the intermediate condition. A refinement inserting another lane's involution twice can preserve the full product but change the first read. This last control only applies to refinements admitting such insertions.

## A classification on ordered energy records

Take any finite ordered vector of nonnegative weights of total one. A deterministic selector must choose a positive bin. Require that **every** merger of consecutive bins by addition maps its fine winner to the coarse winner. This is a proposed test on summaries. It exceeds the native maps until each such merger has a response realization. It assumes selection uses only the ordered weights.

Write $S(t)=1$ if the first bin wins on $(t,1-t)$ and $S(t)=0$ otherwise. Soundness gives $S(0)=0$ and $S(1)=1$. For $s\le t$, consider $(s,t-s,1-t)$. If $S(s)=1$ the fine winner must lie in the first bin. Merging the first two then forces $S(t)=1$. Thus $S$ is monotone. For any ordered vector with cumulative weights $C_j$, merging at each boundary shows

$$
\text{winner}\le j \quad\Longleftrightarrow\quad S(C_j)=1 .
$$

Conversely every such monotone Boolean cut selects the first crossing of the cumulative weights. It skips zeros and commutes with every contiguous merger by the displayed equivalence. Classically this is a quantile, including the convention at equality. First positive, last positive and interior cuts all pass. If only ordered support is retained, the only possibilities are first and last positive. Indeed all two-positive inputs must then give the same answer, fixing $S$ on $(0,1)$. No universal algorithm deciding exact support of arbitrary real names is implied. See `Phase3_0198/GenesisDRPRecordLogic.lean` and `GenesisDRPXorBoundary.lean` in the same directory.

**Restart inside a selected block.** Strengthen the test by requiring that the fine winner inside a selected positive block agree with a fresh application of the same selector to the renormalized weights in that block. Then only first and last positive survive, even when weights are retained. For $0<t<1$ and $S(t)=1$, split the first bin of $(t,1-t)$ in relative proportions $(t,1-t)$. Restart chooses the first sub-bin. Merging all the rest proves $S(t^2)=1$. Iteration gives $S(t^{2^n})=1$, hence by monotonicity $S(s)=1$ for every $s>0$. If instead $S(t)=0$, split the second bin in the same proportions. Restart chooses the last sub-bin. Merging all earlier bins gives $S(1-(1-t)^2)=0$, so $S(s)=0$ for all $s<1$. Apply this dichotomy at $t=1/2$. Both endpoint rules do satisfy restart. A further requirement that constructing a later positive block may never revise a winner already obtained from an earlier positive prefix selects first positive alone. These are additional requirements on the readout. A history-dependent rule transporting a residual phase into the selected block need not satisfy fresh restart.

This changes the symmetry question. A labeled ordering permits a selector even on equal weights, because exchanging the two bins no longer preserves that ordered input. Yet keeping a fixed order and a fixed selector on repeated identical preparations yields a constant label. For the balanced bank this gives an error of $M/2$ against either target count after $M$ trials. It also leaves the positive competing record in the actual writer untouched.

**Conditional frequency control.** For a full block of $M=2^k$ ordered binary ranks $m=0,\ldots,M-1$, choose the cut $S_m(t)=1$ iff $m/M<t$. The number of selected labels in a prefix of weight $c$ is exactly $\lceil Mc\rceil$. Hence each prefix and each contiguous interval has absolute count discrepancy less than one by subtraction of the two rounding errors. The same trial commutes with every contiguous merger. This requires an actual traversal of ranks, a coupling to the cumulative record weight and a rule making the decision effective. The bare availability of all words supplies none of these trial dynamics. For real reads near the threshold require certified separation or an explicit tie procedure. A chosen counting rule does not establish a stochastic law.

The remaining physical test is to exhibit a common native interaction that reads the ordered difference, changes later eligibility through the same resource, preserves the full energy ledger and reproduces frequencies without adding an unobserved trial schedule. A retained first-label witness and the absence of a second eligible event must be checked separately.
