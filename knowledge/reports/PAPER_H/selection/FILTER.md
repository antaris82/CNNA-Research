# When the mean is an orthogonal projection

[MeanProjectionDraft.lean](MeanProjectionDraft.lean) imports only [MeanResponseDraft.lean](MeanResponseDraft.lean). The new declarations have the prefix `LocalStar.Rootless.MeanProjection.`. They concern the full named real Ω energy completion at any fixed pin. The result is conditional on an exact relation between the two actions.

## The required relation

Let $T$ and $S$ be involutions self-adjoint for the native pairing $B$. Suppose that $T$ fixes every displacement caused by $S$,

$$
T(Sx-x)=Sx-x\qquad\text{for all }x.
$$

The theorem `projection` takes this hypothesis directly. The alternative `projection_read` takes the equivalent displacement identity $TSx-Sx=Tx-x$. Both signatures orient self-adjointness as $B(x,Ty)=B(Tx,y)$ and likewise for $S$. No continuity, eigenbasis or external spectral decomposition enters the argument.

Mere commutation would be insufficient. For instance $T=S=-I$ commute and are self-adjoint involutions. Their mean reverses the sign of a nonzero vector, whereas its square fixes the vector. This elementary control is an analytical observation. The displacement hypothesis fails on that vector.

## What survives one application

Define $Mx=(Tx+Sx)/2$. The structure `Projects` contains the following consequences.

| Field | Exact statement |
| --- | --- |
| `product` | $Mx=(x+TSx)/2$ |
| `idem` | $M(Mx)=Mx$ |
| `self` | $B(x,My)=B(Mx,y)$ |
| `fixed` | $Mx=x$ exactly when $Tx=x$ and $Sx=x$ |
| `range_iff` | $y$ is an output of $M$ exactly when $Ty=y$ and $Sy=y$ |

The proof pairs the displacement identity against every test vector. This gives $I+TS=T+S$ in all pairings. Transposing gives the same relation for $ST$. Involutivity then makes the output of the mean fixed by each action. On their shared fixed space the mean returns its input. The theorem `product_fixed` also shows that $TS$ has exactly that fixed space.

For any common fixed vector $y$, `orthogonal` gives $B(y,x-Mx)=0$. Consequently `residual_budget` gives

$$
E(x)=E(Mx)+E(x-Mx).
$$

Thus a fixed pair applied through its mean filters out the residual in one step. Repeating that same mean cannot generate a continuing clock on the output. The original product $TS$ is a different operation. A time-dependent sequence of pairs or a retained difference channel would require a separate dynamical argument.

The proof identifies what this specified mean keeps. It does not impose exchange symmetry on the underlying construction or show that the full evolution implements the filter. Orthogonal projection alone supplies neither a random outcome nor a measurement rule.

## Verification

The isolated module compiled with Lean 4.35.0 using one worker and passed `leanchecker -v MeanProjectionDraft`. The hypotheses must be instantiated on the chosen native actions before drawing conclusions about a particular pair.
