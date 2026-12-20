# Inverting the native profile Gram kernel and testing a proposed dynamics

## Domain and provenance

This is an isolated ChatGPT derivation for Paper H, with a matrix result for D1 and a dynamical compatibility test for D2. It formalizes the pointwise inversion proposed in §1 of [Response elasticity](https://github.com/antaris82/CNNA-Research/blob/1f82099563a6c02ef8b66bfff1ab4f05f2dff969/knowledge/reports/PAPER_H/ancestral_steering/RESPONSE_ELASTICITY.md). It uses the project carriers and sums. There is no assumption of a classical Hilbert realization or of a measured physical time.

The parameter `b` in the source is the arity index. Write \(q=b+2\), \(a=1/q\), \(\rho=1-a\). The index set consists of **all** finite `R248Word b`, with the newest edge first. A child of \(v\) is \(i::v\). The wider arity index \(d\ge b\) is unrelated to distance. Fix an ambient origin \(o\) and any admitted child \(c\). In the native energy completion take

\[
z_v=\operatorname{r249Profile}(o,b,d,h_d,v\mathbin{++}[c]),\qquad A=\operatorname{r248CEnergy}(b,d).
\]

The common suffix places the observation origin at an actual child. It lets us use the nonempty-word theorem `p3df_profile_pair_descendant` from Phase3_0108.ProfileGram throughout the chart, including its boundary. The prefix extension of the stored word is the descendant operation. The proof uses `r249_trichotomy`, `r251_disjoint_of_no_reach`, the projection identities, and `gram_rebase` to cover every pair. In particular `profile_gram` yields \(\langle z_v,z_w\rangle=A G(v,w)\) with \(G=q^{-n}\) at comparable words separated by \(n\) edges and zero for incomparable words. This lifts the existing comparable-pair result into a full chart. It does not derive a new ancestor-pair formula.

## Local inverse

For a scalar column \(f\) define

\[
D f(v)=f(v)-a\sum_i f(i::v),\qquad
Qf([])=\rho^{-1} Df([]),\qquad
Qf(i::v)=\rho^{-1}(Df(i::v)-aDf(v)).
\]

The recursive ancestral kernel \(T(v,w)\) records \(q^{-n}\) when \(w\) is an ancestor of \(v\), including equality. Then \(G=T+T^{\mathsf T}-I\). The finite alphabet count and the unique incoming edge give \(DG(\cdot,w)=\rho T(\cdot,w)\). Subtraction at the parent removes all strict ancestors. In `left_inverse`, `right_inverse` and `precision_symm` this yields both pointwise inverse identities with a symmetric stencil. Each multiplication uses only a finite row or column of \(Q\).

| Position | Entry of \(Q\) |
| --- | --- |
| Observation origin | \(q/(q-1)\) |
| Other diagonal | \((1+1/q^2)/\rho\) |
| Parent and child | \(-1/(q-1)\) |
| Distinct siblings | \(1/[q(q-1)]\) |
| Remaining off-diagonal pairs | \(0\) |

The two rows of child terms in the factorization produce the positive sibling entry. The sibling overlap itself vanishes. The boundary has all its children and no admitted parent. An artificial leaf cut would change the inverse.

Apply the same local linear combination to the vectors \(z_v\), giving \(y_v\). Theorems `native_dual` and `native_precision` prove

\[
\langle z_w,y_v\rangle=A\delta_{vw},\qquad
\langle y_w,y_v\rangle=A Q_{vw}.
\]

This is an exact realization on the energy carrier. The factor \(A\) remains explicit. For \(d>b\), `dual_coefficient` recovers each coefficient times \(A\) on duplicate-free finite lists. Any such combination with a specified nonzero coefficient has nonnegative, nonzero energy by `finite_definite`. This formulation keeps constructive nonzero distinct from positive apartness. For \(d=b\), all profiles vanish by `equal_width_degenerate`.

## Dynamical test

For a skew operator \(K\), consider the extra hypothesis \(-K^2 z_v=y_v\) at a single site. This is the equality of the dynamical stiffness with the precision action transported through the profile family at that site. By `DynamicsCore.stiffness_pair` and `stiffness_test`,

\[
\langle K z_v,K z_w\rangle=A\delta_{vw}\quad\text{for every }w.
\]

In particular the graph state \((z_v,Kz_v)\) has Hamiltonian \(A\) and vanishing Lagrangian in the convention of `DynamicsCore`. At strictly wider arity, any of the following rules out that identification at \(v\).

- A silent profile or an identical velocity at another profile.
- A scalar action of \(-K^2\) on \(z_v\). Its own pairing would force the scalar to be one, whereas its child pairing would force a nonzero overlap to vanish.
- A vector in the kernel of \(K\) represented by a finite profile sum with a nonzero coefficient at \(v\). In particular this covers a common fixed vector of a finite family of actual histories by `HistoryDynamics.aggregate_fixed` and `history_obstruction`.

The test requires the stated witness. It neither asserts that every history family has such a fixed vector nor rules out all autonomous generators. Remaining work includes the bounded inverse statement on a completed coefficient space, convergence of any infinite aggregation in the native calculus, and testing that specific generator against the local dual. No wave law, preferred temporal parameter or unique record follows.

## Verification

With `DynamicsCore`, `HistoryDynamics` and the native imports available, `lean -j1 -DwarningAsError=true -o Precision.olean Precision.lean` exited zero. All 46 public theorems under `LocalStar.Rootless.ResponseDynamics.Precision` passed the isolated axiom check with dependencies contained in `Quot.sound` and `propext`. This is author evidence only.

The separate scoped command `leanchecker -v Precision` also exited zero with the isolated work directory and the native Lake build library on `LEAN_PATH`, leaving sysroot discovery to Lean. A first scoped invocation with a repeated sysroot path timed out at 12 seconds. The successful run used the same module. Only the scoped result is used.
