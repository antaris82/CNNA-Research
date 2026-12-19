# Agreement, composition and the stable mean

[SharedTicksDraft.lean](SharedTicksDraft.lean) · [JoinedMeanDraft.lean](JoinedMeanDraft.lean) · [Two stars on one carrier](JOIN.md)

Keep the actual joined stars at $u$ and $v=u\cdot i$, for either $i<2$. The arity-three parent projection $D_1$ is a summand of the first child sum $E_0$. Write $T=W_0^3$, $S=W_1^3$. All operators below are on the same real energy completion at $u$. The public names start with `LocalStar.Rootless.SharedTicks` and `LocalStar.Rootless.JoinedMean`.

## Which readouts can belong to a single update?

The results `first_static`, `second_static` and `shared_static` give $D_0T=D_0$, $D_1S=D_1$ and $E_0S=E_0$. The last step uses [the other sibling](SHARED.md). The identity implements both parent prescriptions. Requiring the first child record as well as the second parent record changes the answer. For any nonnegative counts $a,b$ of triples, `matching_iff` proves

$$
(\exists U\ \forall x,\ E_0Ux=E_0T^a x\ \land\ D_1Ux=D_1S^b x)
\quad\Longleftrightarrow\quad a\ \text{is even}.
$$

No regularity or reversibility is required of $U$. For odd $a$ the actual probe $x=y+z$ distinguishes the two records on the shared sector, since $T^2=I$ and $D_1 S^b=D_1$. For even $a$, $U=S^b$ works. Both recorded outputs then equal their original values. This theorem only prescribes the stated projections.

## Sequential operation

Acting first by $S$ and then by $T$ supplies the first operation's output as input to the second. Both maps are self-adjoint involutions. By [the support proof](SUPPORT.md) the displacement $Tx-x$ is supported in $E_0$ and $T$ fixes the kernel of $E_0$. The displacement $Sx-x$ is invisible to $E_0$. Hence

$$
TS=ST,\qquad (TS)^2=I,\qquad T(Sx-x)=Sx-x.
$$

These are `competition` and `residual_fixed`. They do not assert commutation of individual turns, interleaved reflections or other schedules.

## Does averaging have a justification internal to this pair?

Specify that a representative of $x$ must be stable under both triples and must preserve every linear reading $B(u,\cdot)$ conserved by their combined operation. Write $K=\{u:Tu=u,\ Su=u\}$. Then the equations have **exactly one** solution,

$$
w\in K,\quad B(u,w)=B(u,x)\ \ (u\in K)
\quad\Longleftrightarrow\quad
w=Mx=\tfrac12(Tx+Sx)=\tfrac12(x+TSx).
$$

* `actual` discharges every hypothesis of [the projection theorem](FILTER.md) using the native triples. The displacement identity is essential.
* `agrees` identifies $K$ with $\{u:Tu=Su\}$. The theorem `conserved_read` identifies $K$ with precisely the test vectors for which $B(u,TSx)=B(u,x)$ holds for every $x$.
* `output_stable`, `read` and `unique` prove existence and uniqueness. For a stable candidate $w$, test first against $Mu$ for arbitrary $u$. Self-adjointness of $M$ and $Mw=w$ convert this into equality against every $u$, which separates vectors. No choice of a basis or a probability law is used.

Thus the mean is also the two-sample average of the orbit of $TS$. It is determined by the stated stability and observation requirements. This offers a justification distinct from imposing exchange symmetry on the parent and child roles. The physical imposition of these requirements still needs an explanation. The claim covers pairings represented by vectors. No assertion identifies every possible observable with such a pairing.

On the shared probe, `erased`, `retained`, `selected` and `energies` show $My=0$, $Mz=z$, $M(y+z)=z$ and energy $2\to1$. The lost unit is accounted for by [the difference channel](MEAN.md). The mean is a deterministic projection with $M^2=M$ (`stops`). It cannot alone generate either a continuing clock or a rule that randomly selects one of the two unaveraged outputs. Static [Schur reduction](SCHUR.md) solves a different question about free potentials.
