# Which event anchors a future cone?

[TomS, 18 December 2026 at 19:23, edited 19 December, *Einsteins Kisten*, page 6](https://www.physikerboard.de/topic,71596,200,-einsteins-kisten.html) asks which instants at the detector elements anchor the cones when an incoming front interacts with them over an interval. This motivates two distinct mathematical tests. The forum is the source of the question. The proofs below use the native CNNA definitions.

## What the proof assumes

The construction uses the native completion `TreeR QStar`. An event in the comparison chart has null coordinates \(u=t+x, v=t-x\) and transverse coordinates \(y,z\), with equal space and time units. The chart chooses an orientation and an orthonormal Haar frame. The first direction defines a rank-one projector. For the difference \(X\) of two embedded events, `frame_interval` identifies the native reflected pairing with

\[
\langle X,(2P-I)X\rangle = \Delta u\,\Delta v-(\Delta y)^2-(\Delta z)^2.
\]

The theorem accepts any self-adjoint operator acting as identity on the first frame vector and zero on the remaining three. `axis_future` constructs such an operator on every supplied frame. Future reachability requires nonnegative null increments and nonnegative reflected square. The proof uses `r175Embed_difference`, `r175Embed_dot`, `r175Coords_embed` and `r177Lorentz_frame_diagonal` through G663. It does not infer a physically privileged frame, cone speed, emission event or macroscopic spacetime from the tree.

## Extended interactions in one spatial dimension

`later` constructs a two-point supremum by quotient lifting finite `TreeR.SupData`. The construction needs neither a comparison decision on real numbers nor an unrestricted supremum. In a common longitudinal plane, the least common future of events \(a,c\) is

\[
J(a,c)=(\max(u_a,u_c),\max(v_a,v_c)).
\]

`joint_iff` and `joint_unique` characterize this point by its entire future. `joint_boost` proves covariance under positive reciprocal null scalings. For closed causal diamonds \([a,b]\) and \([c,d]\), a point can be reached from *some* event in each diamond precisely when it follows \(J(a,c)\). Reachability from *all* events instead requires following \(J(b,d)\). These equivalences are `possible_start` and `complete_end`. The endpoints must belong to the interaction sets. In the crossed case \(u_a\le u_c, v_c\le v_a, u_c<u_d\), `windows_separated` witnesses a strict difference. A causal diamond includes its interior, so it need not describe the actual detector worldline.

## A counterexample in the four-coordinate chart

Take hits \((t,x,y,z)=(3/2,\pm 3/2,0,0)\). Both \(C=(3,0,0,0)\) and \(D=(4,0,2,0)\) are in their common future. For either hit the two squared intervals are respectively \((3/2)^2-(3/2)^2=0\) and \((5/2)^2-(3/2)^2-2^2=0\).

* `lab_minimum` and `lab_minimum_unique` show that \(C\) uniquely minimizes the chosen coordinate time in the common future.
* `no_least_common_future` proves that no common future point precedes all others. A candidate preceding \(C\) would have both null coordinates equal to three and vanishing transverse displacement, yet it could not precede \(D\).
* `secondLab_future` proves invariance of reachability under an axis interchange followed by a reciprocal null scaling. The second clock reads \(t'=(5t-3y)/4\). It gives \(t'(D)=7/2 <15/4=t'(C)\). The proof of `no_common_clock_minimum` uses that strict inequality. It does not require \(D\) to minimize the second reading.

This refutes a universal rule that chooses a detector event solely as the causally least common future or as a coordinate-time minimum shared by all laboratories. A detector may still supply a particular comoving clock. A physical measurement model must derive which local interaction points enter the comparison and whether one protected record forms. No uniqueness theorem for that record follows here.

## Scope of verification

The isolated Lean 4.35.0 source `ConeTime.lean` was compiled using `lean -j1 -DwarningAsError=true -o ConeTime.olean ConeTime.lean`. The 39 public theorem probes reported only `Quot.sound` and `propext`. This is ChatGPT-authored candidate evidence. Independent review, integration and any empirical identification remain open.
