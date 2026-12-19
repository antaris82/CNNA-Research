# A single map for every preparation

[ProjectiveDynamicsDraft.lean](ProjectiveDynamicsDraft.lean) · namespace `LocalStar.Rootless.ProjectiveDynamics`

Fix a pin and write $H$ for the named global energy completion. The index $a$ runs over actual anchors (root, arity index). $P_a$ is energy re-minimization. Each prescribed rule $S_a:H\to H$ is tested **only on** $P_aH$. It may be nonlinear. We ask for a single $U:H\to H$ such that

$$P_a Ux=S_a(P_a x)\qquad(x\in H,\ a\text{ arbitrary}).$$

For a fixed $U$ and one anchor, `factors` gives a necessary and sufficient test. Inputs with the same $P_a$ image must have identical projected successors. Sufficiency uses the particular extension $L(z)=P_a U z$ and idempotence. This statement does not require invertibility, continuity or energy preservation.

## Reconstructing the operator

* `necessary` uses projection absorption. For every $a\le d$ one must have $P_a S_d(P_d x)=S_a(P_a x)$. Equality of indices is included. This forces the output to be in the right fiber. `unique` uses separation by all anchors from R75. Any two solutions agree, regardless of how constructed.
* For existence fix any R77 monotone cofinal schedule $c$. The draft supplies `schedule` via `p3dotOut` from Phase3_0130. It moves the root up the spine **and** increases arity. Increasing arity at just one fixed root need not probe other cones.
* `Track` takes each **input name** $X$ to actual output names $B_{X,n}$ for $S_{c(n)}(P_{c(n)}[X])$ and to a modulus $m_X$. For $i,j\ge m_X(k)$ their squared energy distance must be at most $\varepsilon_k$. Neither an output limit nor a map between equivalence classes is assumed. The modulus may depend on the input name. Boundedness or formal consistency of finite observations alone is not this certificate.
* `bundle` builds an R75 projection family from compatibility. `tracked` uses the R73 distance equivalence. G548 constructs a named diagonal. By R77 its class has the desired projections at every anchor (`matches_bundle`). R75 injectivity makes the class independent of the input representative. Only now does `step` descend by quotient lift. This builds an actual function from supplied data without extracting arbitrary witnesses from propositional existence. Compare the represented-family theorem in R78.
* Thus `existence_iff` proves existence **iff** compatibility **given a track**. It does not derive a track from arbitrary data or from the existence of an abstract operator. `independent` compares any two successful schedules and tracks. No separate compatibility of their chosen names is needed.

## Composition and clocks

`iterates` proves exact restriction for every finite iterate. Given a family of tracked coherent laws indexed by an arbitrary type, `identity_iff` and `composition_iff` equivalently test the identity and $U_u=U_t U_s$ by testing them on each projected input. These are pointwise laws. A real time parameter, chronological order and continuity are additional questions.

For a second test suppose a regional tick of $L$ at $a$ means $i$ applications of $U$, and a tick of $M$ at $d\ge a$ means $j$ applications. Whenever $mi=nj$, `common_tick` requires

$$P_a M^n(P_d x)=L^m(P_a x).$$

This follows by iterating the two laws and using projection absorption at the same global time. `aligned` also allows alignment by equality of the two global iterates. One mismatch rules out the proposed synchronization. Equality at a few return times cannot establish a common generator. The hypotheses do not infer tick lengths from the arity order.

The complementary [extension test](COMPLETION.md) instead prescribes complete output vectors on a dense core. The two problems use different input data. An exact law for a lossy observation may fail even when the underlying operator is already defined on every completed vector.
