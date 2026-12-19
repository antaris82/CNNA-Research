# Paper H · What returns when a star is visited again?

[Paper H](../README.md) · [Earlier resonance result](../selection/README.md) · [Joint Lean inspection](joint/README.md) · [Exact comparison](CONTROLS.md)

Research supplement of 19 December 2026. **CL-227 through CL-234 are open, unsealed review obligations.** These are proofs in native Lean drafts. None changes a sealed candidate, an integrated theorem or a paper release.

## What was hidden by a three-turn read?

The binary star with ternary children and the ternary star with nine-way children meet on the same ternary sector. The observations use the same named real Ω energy completion and the same comparison pin. Denote the two individual turns by $W_0,W_1$. Each is the product of the parent reflection and the admitted child reflection, with the latter applied first. The completed triples $T=W_0^3$ and $S=W_1^3$ commute. Their mean $M=(T+S)/2$ is the [common stable projection](../selection/TICKS.md).

The new [packet](INTERLEAVE.md) obeys $Mr=0$ but $\langle X,D_1 M W_0r\rangle=-1/32$ on the actual shared sector. The individual turns fail to commute on it. The two preparations $z+r,z-r$ agree on $M$ and total energy. Their next retained outputs under the parent turn differ even up to sign. A [second witness](REVERSE.md) establishes the one-read obstruction for the child as well.

Fix either turn $W$ and read $r_n=MW^n x$, leaving the full state in motion. **Two consecutive vector reads are necessary and sufficient** to predict the subsequent reads for all preparations, with the chosen turn known. For the parent take $Q=E_0$, the first child sum. For the child take $Q=I-E_0$. The exact [update](READS.md) is

$$
r_{n+2}=M\big[2WQ r_{n+1}-(2Q r_n-r_n)\big],\qquad r_{n+3}=r_n.
$$

This is a discrete predictive law. It does not reconstruct every preparation. If the state is physically replaced by $Mx$, the two preparations become identical. A [stored contrast](MEMORY.md) allows a reversible single reduction. Exact reproduction of all the iterates $M^n$, including the original reading at zero, excludes any globally periodic dilation for the discarded directions. A single detector outcome has not been selected.

### What if the operation changes?

The [switching theorem](SWITCH.md) identifies which extra observations matter. Even the whole child-only sequence and input energy can miss a difference that the next parent turn exposes. If two preparations agree on the three reads before, between and after one turn of each kind, in either order, then their reads agree for **every** common continuation using these two turns. This determines all later readings on realized data without reconstructing the state. The schedule is still an input.

## What does refinement do to the clock?

The finite arity restricts a view of one Ω. Increasing it neither creates the omitted children nor specifies when to revisit them. A stage may also change the selected root. The following limits all use fixed inputs on a common completed space. Throughout the table every child arity is at least its parent arity and the lower bound on parent arities tends to infinity.

| Execution being tested | Result | Boundary of the result |
|---|---|---|
| One turn at each growing view | The asymptotic action reverses the outgoing row of the selected root and preserves the other rows | Strong comparison on fixed inputs. A moving edge can defeat uniformity |
| One star per stage, any finite repetition count | **Every attained strong operator limit squares to the identity** | The stage can change roots and arities. Within a stage both stay fixed |
| Mixed word of length $l$ with minimum arity at least $q\to\infty$ and $l^2/q\to0$ | Visit parity determines the comparison. The squared operators converge strongly to identity even if the operators have no limit | At or above order $\sqrt q$ this bound alone is inconclusive |
| Monotone cofinal R77 anchors | Any powers of each stage's one star converge strongly to identity | The selected root eventually leaves each fixed node |
| One continuing history with a single turn per stage, growing arity and every root recurring | Strong convergence is possible exactly for zero input, with zero limit | The result does not concern convergence of regional reads or merely weak convergence |

The logical point in the second and third rows is elementary. A common time law would satisfy $U_t=U_{t/2}^2$. If every half-step is a strong limit in one of these two classes, $U_t=I$ for every $t$. Even a large repetition count at one star cannot by itself turn the [tracked local phase](../selection/LIMIT.md) into a nontrivial strongly realized time flow on this carrier. There is no general impossibility result for autonomous Ω dynamics.

## What remains to be constructed?

* **Discrete construction.** The [two recurrent schedules](VISITS.md) cover every finite family arbitrarily late at the same growing arities. At one chosen root their visit counts after $2n$ stages differ by $n$. An intrinsic execution rule has to decide among such schedules or prove their observable equivalence. Repeated coverage is weaker than eventual containment.
* **First interface.** Identify physically comparable records, preparations and a common duration across refinements. The proof of two-read prediction assumes one known fixed turn. For a switch, three reads spanning both turns give observational determinacy. Extend this test to growing families of neighboring stars and changing arities. A nontrivial strong flow built solely from mixed words would need to escape the vanishing-cost argument at some half-step. No particular critical rate is selected.
* **Second interface.** A semiclassical comparison still needs an evolving family of states and observables, error control and a limit law. Lorentz covariance, the generator and positivity of physical energy require separate proofs on that common structure. Preservation of the Ω energy norm alone supplies none of them.

A sampler that only sees each completed triple misses intervening changes. This demonstrates loss of information at a chosen resolution. It does not prove that intervals of physical time are absent. An apparently permanent record, an irreversible reduced evolution and a unique observed event remain distinct requirements.

## Review map

| Obligation | Evidence and proof scope |
|---|---|
| CL-227 | [Parent packet](INTERLEAVE.md), [child witness](REVERSE.md), [two-read rule](READS.md), [finite controls](CONTROLS.md) |
| CL-228 | [Contrast and reversible storage](MEMORY.md) |
| CL-229 | [Outgoing edge](ROOT.md), [other stars and uniform powers](OTHER.md) |
| CL-230 | [Extension from edge units](LIFT.md), [sign changes and strong convergence](LIMIT.md) |
| CL-231 | [Word estimate](WORD.md), [parity, squares and divisible time](WORDLIMIT.md) |
| CL-232 | [Repeated covers and visit counts](VISITS.md), [moving roots and carried histories](LIMIT.md) |
| CL-233 | [One star per stage, all powers](POWER.md) |
| CL-234 | [Arbitrarily delayed switch and the three-read criterion](SWITCH.md) |

Use the [source manifest](joint/sources.tsv) for exact dependency order and hashes. The catalogue points to one entry module per obligation. The linked notes specify all companion modules. Formal candidate review begins after reservation, adoption and sealing under the repository workflow.
