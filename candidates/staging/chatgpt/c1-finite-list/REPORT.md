# C.1 §14.1 and A.2 §8.1 · One formula for a finite list

## Statement and scope

Editor request to formalize the analytical inference in [C.1R9, §14.1](https://github.com/antaris82/CNNA-Research/blob/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers/C.1/CNNA_C1R9_EN.tex#L534-L544), using the actual shift of [A.2R14, §8.1](https://github.com/antaris82/CNNA-Research/blob/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers/A.2/CNNA_A2R14_EN.tex#L1910-L1919). This is an isolated proof supplement at base `1f91a2127cb34fcc04724cb8ab4554310972d50e`, Lean 4.35.0. There is no assigned or sealed change ID for this supplement.

[`c1_global`](C1Global.lean#L97-L109) constructs $H$ and $J$ on the real oriented edge space before quantifying over the gauge vertex $p$. It proves $H=H^*\geq 0$, $H^2=K^*K$, dense range of $H$, $K=JH$, $HJ=JH$, preservation of the norm and $J^2=-I$. For each $p$ let $\mathcal F_p$ be the unital real algebra of sector projections. The same $J$ satisfies

$$
\forall (x_1,\ldots,x_m),\ \forall\varepsilon>0,\quad
\exists X,\ \forall i,\quad \|(\operatorname{eval}_p(X)-J)x_i\|<\varepsilon,
\qquad
\operatorname{dist}(J,\mathcal F_p)=
\operatorname{dist}(J,\overline{\mathcal F_p}^{\,\|\cdot\|})=1.
$$

$X$ is an actual `R181ResponseExpr`. The list can be empty or contain repetitions. The formula may depend on the list, the precision and $p$. For $0<\varepsilon\leq1$, [`c1_witness_outside_list`](C1Omega.lean#L121-L127) provides a unit input outside the list with error at least one for that same successful formula.

[`c1_named_global`](C1Global.lean#L111-L130) transports this particular polar factor to `OmegaHaarNamedEnergyCompletion p`. It proves the intertwining identity, pairing preservation and the square law there. On a given list of native vectors at precision $k$, one expression bounds every **squared** error by `TreeR.ofQ (TOField.eps k)`. Every formula has a unit witness of error energy at least one.

## Reuse and dependencies

- The native carrier is the [quotient of named Cauchy data](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G546HaarTrackedEnergyCompletion.lean#L70-L76). [G548](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G548HaarCompletionDiagonal.lean#L108-L125) proves completeness for a sequence with modulus and a family of representing names.
- Native catalogue anchor [`LocalStar.Rootless.r185Expr_real_eigenline`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G708HaarAlgebraComplexClassification.lean#L12-L41) gives a scalar eigenline at a label determined by the expression. G603 supplies `r166Real_eq_neg_zero`. [`p3cx_global_real_commutant_scalar`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0100/GlobalCommutant.lean#L140-L147) sends every additive, homogeneous endomorphism commuting with every sector to one common scalar action.
- CL-23 supplies the real [carrier](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeRealCarrier.lean#L16-L17), [self-adjoint sectors and evaluation](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeRealOperators.lean#L130-L158), [algebra](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeRealRank.lean#L158) and [scalar commutant](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeRealOnto.lean#L159-L190). The latter explicitly invokes the native scalar theorem. The comparison catalogue keys have the form `comparison:Bridge.EdgeCStar.OmegaEdgeRealOnto::omega_real_commutant_scalar`.
- The scoped search included the native response algebra, the comparison edge modules, the catalogue anchors and CL-19. CL-19's `sot_operator_gap` concerns a different witness and a regional union with lower bound $2\sqrt2/9$. The real bicommutant identity alone does not provide the approximating expression or a norm distance. The precise declarations and imports of this supplement are in its seven source files.

## Derivation and countercheck

Jan Seeck raised the local versus global question. The proof contributions are **Claude** ([eigenline gap and finite-test contrast](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201781756)), **Dot** ([direct real finite-sum argument and sharp distance](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8202020026)) and **ChatGPT** (Lean proofs, the explicit real square root iteration, coordinate proof of injectivity and carrier transfer). These analytical contributions count for provenance. None of the three can independently accept the combined proof under [the repository protocol](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/INTEGRATION_PROTOCOL.md#L27-L33).

1. [Native proof](C1NativeGap.lean). Pairing preservation and the square law give $\langle x,Jx\rangle=0$. On G708's unit eigenline the error energy is $s^2+1$. The zero expression has error energy equal to the input energy. The native bicommutant lemma also derives $TJ=JT$ from the scalar commutant without assuming linearity of $J$ separately.
2. [Finite lists](C1FiniteTests.lean#L110-L132). In a finite Hilbert sum take the closure of the diagonal orbit of the tuple. Self-adjointness makes its projection commute with each diagonal generator. Its blocks therefore commute with the target whenever the target is in the bicommutant. Projecting the tuple proves membership in that closure. The coordinate bound then uses one orbit point for all tests. [On Ω](C1Omega.lean#L22-L68) this works for any bounded real-linear target. The two inclusions for `c1_expression_range` also check the coefficients.
3. [Shift](C1Shift.lean). Each edge is uniquely a predecessor and a child label. Square summability gives an isometry. Two nonzero weights give a uniform bound $|w_j|\leq c<1$. If $Kx=0$, then $Sx=S^*x$, hence $\langle S^2x,x\rangle=\|x\|^2$ and $S^2x=x$. Every coordinate is bounded by $\|x\|c^{2n}$ for all $n$, hence vanishes. This avoids assuming strong convergence of adjoint powers.
4. [Modulus](C1RealModulus.lean) and [polar factor](C1Polar.lean). For skew $K$ with $\|K\|\leq2$, set $B=I+K^2/4$. The norm bound $\|B\|\leq1$ suffices. Iterate $R_0=0$, $R_{n+1}=(B+R_n^2)/2$. The scalar iteration with $B=1$ bounds both the norms and the differences. Its monotone bounded convergence makes the operator sequence Cauchy even at the endpoint. The limit gives $H=2(I-R)$. Injectivity gives dense range of $H$. Extend $J(Hx)=Kx$ by isometry, then prove commutation and the square law by density.
5. [Weights](C1Global.lean#L13-L95). The prescribed cumulative mass is $0,1/8,(1-1/q)^2$ at $q=0,1,q\geq2$ respectively. Nonnegative square roots of consecutive differences give equal first weights, the stated prefix sums and squared sum one. The prescription is an additional choice of generator. The general polar theorem works for any square-normalized real weights with two distinct nonzero entries. The primitive conductances are unchanged.

## Primary sources

The statements and hypotheses come from the two pinned CNNA manuscripts above and the [weighted-shift construction](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md#L9-L23). The comparison uses Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`, including the [orthogonal projection criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L180-L194) and [extension along an isometry in norm on a dense range](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Extend.lean#L190-L206). The real finite-list proof is given directly. No complex density theorem or external polar-decomposition axiom is assumed.

## Implementation and build evidence

[Dependency record](dependencies.log) · [Lean, replay and public declarations](check.log) · [isolated Lake run](lake.log) · [axioms across the bridge](origin.log).

The local source index matched Git tree `302b5257d275d47a4ea4ddda203c3683c40347a0`. Each of the 1,024 native and six Bridge source blobs was checked against that tree. For this dependency closure, the compiler was invoked as `lean -j2 -DwarningAsError=true -o <module.olean> <module.lean>` in the registered source roots. The external Mathlib dependencies used cached compiled artifacts for the pinned manifest. The seven new modules were compiled into an empty output directory and checked one by one with `leanchecker -v`. This replays each module over its imports. The additional Lake build uses an isolated seven-module package with the built dependencies linked into its search path.

For reproduction on a checkout containing this supplement with the comparison dependencies available, run from the repository root.

```bash
proof="$PWD/candidates/staging/chatgpt/c1-finite-list"
cd CONTINUUM_RESEARCH/MATHLIB_BRIDGE
lake build +Bridge.EdgeCStar.OmegaEdgeRealRank +Bridge.EdgeCStar.OmegaEdgeRealOnto \
    +Rootless_Global.G708HaarAlgebraComplexClassification \
    +Rootless_Global.G603MarkedShellSpinAction +Phase3_0100.GlobalCommutant
lake env bash "$proof/check.sh"
lake env bash "$proof/lake_check.sh"
```

The local runs used `bash check.sh` and `bash lake_check.sh` with the compiled dependencies in `LEAN_PATH`. Both exited 0. An earlier multi-module replay process was killed. Sequential replays succeeded. An initial scratch Lake setup omitted the external search path. The included isolated Lake script supplies those dependencies explicitly. No repository-wide build, fresh replay of all imports, remote host run or independent acceptance is claimed.

## Result and remaining obligations

The mathematical assertion of C.1 is proved in Lean. The five public native results depend only on `propext` and `Quot.sound`. The 38 public comparison declarations stay within those axioms plus `Classical.choice`. The compiled proof of `c1_named_global` still uses choice. A theorem about native inputs can depend on a classical construction.

In particular, [`sampleLimit`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/RealEvaluation.lean#L50-L70) selects a real limit, [`approximant`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/RealEvaluation.lean#L216-L237) selects rational approximants and [`approximatingStage`](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeRealOnto.lean#L89-L129) selects a stage at each precision before reconstructing a native name. The real orbit projection and the real polar construction also carry classical dependencies. The axiom report describes these proofs. It establishes no logical necessity of choice. A fully native construction of the polar factor and a native proof of simultaneous density remain separate work. There is no claim of approximation by reflection words alone, an executable selection algorithm, or a single uniform approximation below distance one.

## Integration and paper placement

This unsealed evidence branch changes no production imports, catalogue, reservations, votes, manuscripts or release tags. For future integration the algebraic and energy results in `C1NativeGap` belong on the native side. The other six modules belong in the comparison project. The relevant paper locations are C.1 §14.1 and A.2 §8.1. Independent eligibility and the ordinary integration process remain unresolved for the combined submission.
