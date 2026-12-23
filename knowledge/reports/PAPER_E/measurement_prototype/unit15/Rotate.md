# A fixed rotation of all control factors

The terminal import is `Unit15TRotateStrict`. All results belong to
`CNNA.PaperEUnit.Transport` or its nested namespace `Orbit`.

## Operator on the entire existing register

For fixed \(n\), `Bank p n` has \(2^n\) sectors. Each sector is an
existing `R180ComplexVector p`, with the same external complex scalar and
Hermitian form as in `Unit15Network`. Take \((c,s)\) from
`ffFoilAdjacentCoord TreeN.zero`. Its norm identity is `control_angle`.
Mix each pair of sectors differing at a chosen factor by

\[
   (X,Y)\longmapsto(cX+sY,\ cY-sX).
\]

The two real Ω components of each complex vector undergo the same
linear combination via `r169Frame`. The two entries mixed here are
**sector values**, not the real and imaginary parts of one value.

1. `Unit15TRotateFrame` proves the scalar, adjoint, inverse and pairing
   identities on the underlying Ω fields.
2. `Unit15TRotateStripe` lifts the combinations to two whole subregisters.
   The proof treats both coordinates of the complex inner product.
3. `Unit15TRotateLayer.cross_iso` establishes a unitary rotation at one
   factor. Its inverse replaces \(s\) by \(-s\).
4. `Unit15TRotate.pre_iso` applies the inner factors first and the
   outermost factor last. `unpre` reverses the order and signs.
   `pre_scan` gives the inverse of the combined map explicitly as
   \(\mathrm{unpre}\circ\mathrm{recover}\).

The isometry statements quantify over arbitrary complex registers.
The product input law requires no normalization of \((a,b)\) or \(v\).
Writing \(P_n(v;a,b;d)\) for `supply p v a b n d`, `pre_supply` proves

\[
 U_n P_n(v;a,b;d)=P_n(v;ca+sb,cb-sa;d).
\]

## Actual phase sequence and readout

In `Unit15TRotatePower`, `Orbit.scan_iso` proves that a single scan after
\(k\) rotations is unitary for all \(n,k\). The phase convention is
the reverse of the existing rotor orientation. If \(q_k=\mathrm{turn}(q,k)\),
`Orbit.rotates` reads

\[
 U_n^k P_n(v;q_1,-q_2;d)=P_n(v;q_{k,1},-q_{k,2};d).
\]

Here \(q_k\) is the same coordinate returned by the existing Ω response
iterate in `PaperEPrototype.free`. For unit \(q\), live \(v\), \(d=1\),
the final meter \(m\) satisfies `Orbit.rotated_meter`

\[
  m + q_{k,1}^{2n}(1-\mathrm{lamp}(v))=1.
\]

In particular, starting with Ready and one occupied sector
\(P_n(\mathrm{Ready};1,0;1)\), the rotated sector amplitudes are generated
by \(U_n^k\). With the existing phase orbit \(z(k)\), `Orbit.ready_meter`
gives \(m=1-z_1(k)^{2n}\). Thus \(m=0\) if \(k=0\) or \(n=0\).
For every positive finite \(k,n\), `Orbit.never_full` proves

\[
                            0<m<1 .
\]

The strict bound uses the nonvanishing doubled-angle response
`observable_lag` and the arithmetic orbit invariant `second_ne`.
The positive square estimates use the actual rational coordinates of the
orbit. No assumption about distance to a threshold enters the proof.

## Scope

The same register rotation is reused at each of the \(k\) steps.
The choice of when to apply the final scan is external here.
An identity of phase trajectories does not supply a physical coupling
from a source to the register or an autonomous clock selecting that scan.
The upper bound concerns this initial sector, this rotation and the
existing meter. It puts no upper bound strictly below one on all possible
input states. Partial meter response alone does not establish a click.
