# CL-206 · What does one marked loop determine?

[HRectangleDraft.lean](HRectangleDraft.lean) is an unsealed native draft based on `b958a992e8235a604a8268c74121b111e19ee896`. All results concern the real named energy completion, its pairing $B$ and $E(u)=B(u,u)$.

## The path matters

For every legal marking, enlarge each of its two lists by one fresh child. The two reversible paths, left then right and right then left, start at the same marking, end at the same enlarged marking and preserve exactly the same Gram form on every pair of input vectors in the marked plane. Their outputs on the distinguished first vector differ (`ordered_rectangle`). Following the first path and reversing the second produces a loop that moves this vector (`rectangle_loop`).

The construction uses the native nonflat rectangle in G631 and reversible steps in G635. G636 defines based holonomy by agreement with a path on marked vectors. G689 gives the earlier endpoint obstruction. The existing `ConsolidatedRun2/B04MarkedHolonomy` already proves motion at every marking and invariance of that motion under changes of plane coordinates. We retain the two paths and test **two extensions of the very same loop**.

## The complement is additional data

G656 gives an orthonormal marked frame $X,Y$ and unit rotation coordinate $q=(q_1,q_2)$ for the loop. Its motion forces $q_1\ne1$. Two fresh edge labels outside both finite shells yield actual orthonormal reference units $C,D$ perpendicular to the plane. This construction uses G216 without an external dimension assumption. The comparison work in CL-39 also uses reference edges.

Let $T$ be the G639 ambient rotation by $q$ on $X,Y$ with fixed complement. Let $W$ apply $T$ and then the G639 half-turn on $C,D$. Both preserve the entire pairing, have explicit inverses and agree on every marked vector with the same witnessed path (`same_path`, `both_holonomies`, `reversible`). The reference half-turn is a counterchoice permitted by the unconstrained complement. The marked path does not generate it.

No bijective pairing-preserving map conjugates $W$ to $T$ (`no_global_conjugacy`). Every vector orthogonal to $X,Y$ is fixed by $T$. Every fixed vector of $W$ is orthogonal to $X,Y,C$. A conjugator would therefore put the images of three orthonormal vectors in a two-dimensional plane. The proof excludes this by an explicit Gram identity, without assuming that the conjugator preserves the marking.

## A sign-sensitive test and two quadratic tests

The genuine superpositions $P_+=X+C$ and $P_-=X-C$ are orthogonal with energy two. Both maps preserve that energy. In the fixed-reference extension both crossed pairings equal $q_1-1\ne0$. For the alternative extension $B(WP_+,P_-)=q_1+1$ (`paired_test`). Squaring one such reading can hide the difference. With input $P_+$ and the two probes $X-C,Y-C$, the ordered pair of squared readings is

$$
T:\ ((q_1-1)^2,(q_2-1)^2),\qquad
W:\ ((q_1+1)^2,(q_2+1)^2).
$$

Equality would force both coordinates to vanish, contradicting the unit norm (`squared_channels_distinguish`). These are algebraic pairings. Their interpretation as measured probabilities, a physical evolution law, or realizability of both ambient maps by finite R181 expressions remains open.

## Check

See the [joint replay](../joint/README.md) for the Lean 4.35.0 check. Only `propext` and `Quot.sound` occur. G689 was compiled from the pinned source with the existing native dependency cache. With G216, G656 and G689 available on `LEAN_PATH`, replay with `lean -j1 -o HRectangleDraft.olean HRectangleDraft.lean`. No full build or formal candidate review is claimed.
