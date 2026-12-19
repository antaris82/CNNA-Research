# Which microscopic turns can disappear into a continuous time?

[MicroscopicDraft.lean](MicroscopicDraft.lean) · [Earlier frontier criterion](../reactivation/VISITS.md) · [Controlled rotation](MIX.md)

Consider two consecutive positions in a sequence of refined executions. Write $X_n$ for the map from the initial preparation to the earlier position and $W_n X_n$ for the later position, where $W_n$ is one native turn rooted at $a_n$. The first arity tends to infinity and the second is at least the first. Assume $X_n\to V$ strongly on the fixed carrier, with $V$ onto. Then `Microscopic.adjacent_iff` proves
$$
W_n X_n\longrightarrow V\ \text{strongly}
\quad\Longleftrightarrow\quad
\forall u\ \exists j\ \forall n\ge j,\quad a_n\ne u .
$$
Indeed, for each fixed $y$ take $z$ with $Vz=y$. If both sequences tend to the same map, then $\|W_n y-y\|\le\|y-X_nz\|+\|W_n X_nz-y\|\to0$ by isometry (`pullback`). The single-turn [identity criterion](../reactivation/FrontierDraft.lean) now applies. The converse follows by isometry with moving inputs. Only the necessity uses surjectivity.

Even without an onto hypothesis, for a single strongly convergent preparation sequence $x_n\to x$ and a fixed root $u$, the outgoing coordinates after a turn converge to the **negatives** of the original limits (`edge_jump`). If the two state limits agree, all those coordinates must vanish (`vanishing_row`). Squaring the coordinate hides this jump.

## Application to time sampling

If an entire microscopic history converges strongly and uniformly on compact time intervals on each fixed vector to a strongly continuous group, then two consecutive readings whose assigned times both tend to $t$ must converge to the same onto operator $V=T_t$. The criterion applies on each such subsequence. In particular, a repeated visit at a fixed root on shrinking time steps inside a compact interval obstructs this interpretation. This last application uses the stated time and convergence hypotheses. It is not a theorem that every physical limit must be uniform in that sense.

Thus a limit after complete words can exist even though assigning every intermediate turn a place on the same continuous curve fails. The controlled synthesis in MIX has such unsampled intermediate operations. No missing duration in an underlying physical time is inferred. A weaker topology, a projected observable or a changed comparison map requires separate tests.
