# Which weights does one outgoing arm determine?

[GGainDraft.lean](GGainDraft.lean) is an unsealed extension of CL-184, pinned to `8932a488320890b89753a7478fa28312c078131e`. Its only direct import is `GO6CoreDraft`. The real pairing, its quadratic energy $E$, a pin $p$, an admissible site $g$, the outgoing modes $X_j$ and their finite linear span `Arm p g` are those of that draft. The chosen ansatz uses the same real weight $u_j$ in both directions. It has $U X_j=u_j X_{j+1}$, $L X_0=0$ and $L X_{j+1}=u_j X_j$.

## A finite response construction

Evaluate the actual R181 expression `ffWindowDirection p g false (s j)` on $X_j$. Call its output $Y_j$. By `ff_buffer_outgoing`, $Y_j=X_{j+1}$. These vectors are orthogonal with unit energy. Set

$$
P_0=0,\qquad P_{j+1}=Y_j+P_j,\qquad u^*_j=\sqrt{E(P_{j+1})}.
$$

The definition `gainFromPrefix` takes neither a scalar gain nor a bracket as input. The mixed pairings vanish at every step, giving $E(P_n)=n$ by induction (`gain_prefix_orthogonal`, `gain_prefix_energy`). Thus $u^*_j=\sqrt{j+1}$. The first weighted output agrees as a vector with $Y_0$ and $LU-UL=I$ on the entire arm (`gain_from_prefix_first`, `gain_from_prefix_bracket`). Each summand is an individual finite response on its own input. The prefix is a vector sum across inputs.

**Model choice.** Using the norm of the accumulated outputs as a coupling is a prescription. The raw dynamics alone has supplied no reason to choose this prescription. Indeed `gain_prefix_iff` proves that imposing $E(LX_n)=E(P_n)$ at every index has exactly the strength of the unit bracket in this ansatz.

## Characterization for arbitrary real weights

Let $e(n)=E(LX_n)$. This quadratic readout satisfies $e(0)=0$ and $e(j+1)=u_j^2$. For arbitrary real $r$, the following statements are equivalent.

* $(LU-UL)x=r x$ for every $x$ on the arm.
* $e(j+1)-e(j)=r$ for every $j$.
* $u_j^2=(j+1)r$ for every $j$.
* $e(i+j)=e(i)+e(j)$ for all mode indices and $u_0^2=r$.

See `gain_bracket_iff_step`, `gain_bracket_iff_squares` and `gain_bracket_iff_additive`. A common window one step above the input support suffices for both products. On each interior mode the bracket has the stated energy difference as coefficient. Pairing with the unit mode determines the coefficient. Induction on the support certificate extends the converse to arbitrary superpositions. The scalar recursion uses the prior `ff_o6_ladder_gain_forced` from `Phase3_0201.FoilO6LateralLadder`. That file also treats abstract total shifts on the ambient space. Here both factors act on the actual quotient domain. There is no assumption of a total extension.

Additivity is over **indices**, with no postulate of linear energy on sums of vectors. It provides a criterion expressed entirely in measured quadratic values. Its physical validity is open. The scalar, when it exists, satisfies $r=u_0^2\geq0$. First-edge energy calibration $E(UX_0)=E(Y_0)$ then fixes $r=1$. Among nonnegative weights, additivity and this one calibration uniquely select the prefix prescription (`gain_from_prefix_unique`).

## Countertests

* Constant unit weights reproduce every raw forward edge and fail every scalar bracket (`gain_unweighted_counter`). First-edge agreement alone is insufficient.
* Rescaling all weights by $c$ multiplies $r$ by $c^2$ (`gain_rescale`). Doubling the prefix weights still gives nonnegative weights and additive readouts with $r>1$, violating calibration (`gain_scaled_counter`).
* Multiplication by any mode-dependent sign preserves the bracket (`gain_signs`). Nonnegativity is an additional convention for uniqueness.

The construction fixes a dimensionless unit relative to the chosen native response. It leaves physical units, a selected dynamics, an independent reason for the cumulative prescription and extension beyond this arm open.

## Replay

The isolated check and the [joint replay](../joint/README.md) used Lean 4.35.0. With the native dependencies on `LEAN_PATH`, recompile the pinned `GO6CoreDraft.lean` in a temporary directory, add that directory and the working directory to the front of `LEAN_PATH`, then run

```sh
lean -j1 -o GGainDraft.olean GGainDraft.lean
{ echo 'import GGainDraft'
  awk '/^(def|theorem) /{print "#print axioms LocalStar.Rootless.PaperG."$2}' GGainDraft.lean
} > Probe.lean
lean -j1 Probe.lean
```

All 7 definitions and 28 theorems report at most `propext` and `Quot.sound`. The check reused compiled upstream native dependencies. No full repository build or independent candidate review was performed here.
