# The compound word breaks the middle three-turn rule

[CompoundTurnDraft.lean](CompoundTurnDraft.lean) · namespace `LocalStar.Rootless.CompoundTurn` · direct imports `CollectiveSpectrumDraft` and `GridDraft`.

The [single-star rule](../local_global/SAMPLING.md) uses every admitted child. In the [compound experiment](../local_global/LIMITS.md) at $(p,q,m)=(2,3,9)$ one round is

$$V=(R_D R_E)^2(R_P R_D)^2.$$

The rightmost pair uses a **single** child $D$ shared with the next star. Its overlap is $\lambda=1/8$, whereas summing both children for the $(2,3)$ star would give $1/4$. The other overlap is $\mu=1/4$, with squared frame overlap $\rho=1/2$. Counting three compound rounds means twelve individual pairs of reflections (twenty-four reflections). The failure below holds for every positive round count.

## Coordinate identification

Assume the proposed invariant four-dimensional frame $(r,x,B,TB)$ from the compound experiment and the corresponding restriction of $D$ with $r,B$ visible and $x,TB$ invisible. In the conventions of [the coordinate model](../local_global/SPECTRUM.md) take

$$a=7/8,\quad s=3\sqrt7/8,\quad b=3/2,\quad t=\sqrt3/2,\quad c=1/\sqrt2.$$

For $z=(j,k,l,m)$ let $Fz=(j,uk,vl,wm)$ in this frame, using $u=1/\sqrt7$, $v=\sqrt2$, $w=\sqrt{2/3}$. The final coordinate $m$ here is a component, independent of the arity. Set

$$A=j+3k-7l,\qquad C=k-21(j+l),$$
$$Mz=(4A,4C,16(m-l)-3A,-16(3l+m)-3A).$$

The native theorem `intertwine` proves $32VFz=FMz$ by substituting the two coordinate updates over a commutative ring. Its scalar hypotheses are

$$cv=1,\quad 8a=7,\quad 8su=3,\quad 8s=21u,$$
$$32bv=48v,\quad 32bc=24v,\quad 32tw=16v,$$
$$32bw=48w,\quad 32tc=24w,\quad 32tv=48w.$$

The displayed real coefficients satisfy these identities by direct substitution. The square-root substitutions, invertibility over the reals and the embedding of the frame into Ω are separate from the kernel theorem.

## No middle prediction at any positive stride

In rational coordinates let $h=(0,1,0,0)$ and $Jz=(j,l)$. Then $Jh=J0$. On integral inputs the reduction of $M$ modulo two is

$$z\longmapsto (0,0,j+k+l,j+k+l).$$

It preserves the parity of $j+k+l$. Thus $(M^n h)_3$ in one-based indexing is odd for every $n\ge1$. The Lean proofs `propagate`, `orbit_good` and `middle_nonzero` use the native integral grid in `QStar`. The theorem `no_middle_rule` treats every positive rational multiplier of $M$. Its specialization `normalized_obstruction` proves

$$\neg\exists L:\mathbb Q^2\to\mathbb Q^2,\quad
  \forall z\in\mathbb Q^4,\quad J(M/32)^n z=L(Jz)\qquad(n\ge1).$$

In fact $0$ and $h$ give the contradiction for all these strides. They also work with real coordinates because the witness is rational and nonzero. As an exact arithmetic check, the first three unnormalized iterates are

| $n$ | $M^n h$ |
|---|---|
| 1 | $(12,4,-9,-9)$ |
| 2 | $(348,-236,-261,315)$ |
| 3 | $(5868,-8252,4815,3087)$ |

Hence the third middle read for $Fh$ in the assumed frame is $(5868r+4815\sqrt2 B)/32768$. The corresponding read for zero vanishes. This tests deterministic closure for arbitrary inputs, without an equal-energy restriction.

## A separate spectral check

The theorem `trace_scaled` gives $\operatorname{tr}M=-3$. Consequently $\operatorname{tr}V=-3/32$ on this block. A finite-order matrix would have a trace that is a sum of roots of unity and hence an algebraic integer. A rational algebraic integer must be integral.

There is also a stronger analytical check. Substituting $T=131/32$ and $D_{\rm det}=21/8$ into the shifted characteristic polynomial from `CollectiveSpectrum.characteristic` gives

$$32\chi(z)=32z^4+3z^3+14z^2+3z+32.$$

For any root, $y=z+1/z$ satisfies $32y^2+3y-50=0$. The discriminant $6409$ lies strictly between $80^2$ and $81^2$. The quadratic is irreducible over the rationals and its monic form has a nonintegral coefficient. Thus $y$ cannot be an algebraic integer, excluding every root of unity for $z$. No nonzero vector on this real block can have an exact positive period. This spectral argument is analytical. Aperiodicity alone would not have excluded a closed middle read, which is why the parity proof uses two preparations.

## Scope of verification

The isolated Lean module compiled with one worker and passed kernel replay. Inspection of all fifteen public theorems found only `propext` and `Quot.sound` in their combined dependencies. The calculation does not identify this block inside the full Ω action. It places no requirement on autonomous scheduling, irreversible behavior, approximate returns or a physical clock.
