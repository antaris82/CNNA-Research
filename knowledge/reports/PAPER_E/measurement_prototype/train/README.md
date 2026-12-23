# A finite train on the protected Ω register

Unsealed Paper E study, namespace `CNNA.PaperETrain`. This addresses the finite-horizon preparation question. For each fixed length and input there is **one initial vector**, one unchanged protected step and one pair of initially dark registers. All block indices through that horizon, all storage ages and all read addresses are covered by the same vector.

## What is prepared

Write $g=\mathrm{apparatus}$, $f=1$, $c=-3/4$, $G=3033/2048$ and $q_k=(x_k,y_k)=R^kq$. In the existing prototype `read_journey` identifies this last pair with the recovered Ω port state. The calibrated block input is $(x_k,-y_k)$. In chronological order the four signed pairs of source readings are

$$
v_{4k}=v_{4k+1}=0,\qquad v_{4k+2}=c^3 q_k,\qquad v_{4k+3}=-c q_k .
$$

The sign of arm B follows from both the port convention and the source sign. The register array at completion has the late row first. The proof uses the actual isolated `fresh` coordinate for each token, including the two silent rounds. Omitting these rounds would alter the timing.

For $N$ blocks, put $V=(v_0,\ldots,v_{4N-1})$. The initial vector is `AutonomousWrites.start p g f V`. It is computed backwards using the inverse of the native two-contact port. In the native transverse coordinate the single-contact map and inverse are

$$
(e,m')=(ca+dm,-2a+cm),\qquad
(a,m)=(ce-dm',2e+cm'),\qquad d=7/32.
$$

Here $c^2+2d=1$ and the preserved quadratic form is $a^2+(d/2)m^2$. The full state is $X_t=U^t X_0$ with $U=\mathrm{ffDRPProtectedRound}(p,g,f)$. Its projected registers start at zero. For any prefix of $r$ tokens, the state splits exactly into the unused source prepared from the suffix and the stored train of the reversed prefix. This follows by `AutonomousWrites.unforced` on the completed Ω carrier. No boundary input, reset or change of step is used during the run.

This is a **programmed finite preparation**. The precomputation uses the port orbit. The theorem does not show that a running rotor autonomously produces the needed feedback, or that a partial source vector is the isolated four-round source vector. The matched quantities are the actual signed rows and the cumulative cut energies.

## Proof map

1. [TrainBridge.lean](TrainBridge.lean) proves the prefix decomposition, initial darkness, four-round indexing and signed transport. For $k<N$, any age $j$ and both arms, `joint_profile` identifies the two rows at ages $j,j+1$ of $X_{4(k+1)+j}$ with the existing `NullPair.profile p q k j`. Other blocks can be present at other ages. The statement compares the two addressed rows only.
2. [TrainBalance.lean](TrainBalance.lean) computes $S_i(t)=E(P_i X_t)$ by the protected train ledger. With $w_i(k)=q_{ki}^2/2$ and $T=\|q\|^2/2$,
   $$
   S_i(4k)=2G\sum_{r<k}w_i(r),\quad
   S_i(4k+1)=S_i(4k+2)=S_i(4k),\quad
   S_i(4k+3)=S_i(4k)+2G\frac{81}{337} w_i(k).
   $$
   The fourth round adds the remaining fraction. The total energy is $2GNT$ **at every round**. At $4N$ it has all entered the two registers. At positive $T$ this family has no uniform finite energy bound as $N$ increases.
3. [TrainClock.lean](TrainClock.lean) derives an ordinal clock. For $N\ge1$, the read of age $j$ is zero for $t<3+j$. The first value at $t=3+j$ is the signed early coordinate, nonzero on any arm with $w_i(0)>0$. For $T>0$ the greatest occupied joint age at $3+t$ is exactly $t$. At $4(k+1)$ it is $4k+1$. The predicate compares two complete registers, with no assumed decidable equality of arbitrary real amplitudes. The initial dark period is excluded. No physical duration is inferred.
4. [TrainAddress.lean](TrainAddress.lean) uses `CausalRead` on this same state. At age $j$ the register coordinate pairs with the sum of two unit modes and divides by two. Their Ω centres are at indices $2+2j$ and $3+2j$ along the given arm, using `mode_at_center` and `center_step`. A further $r$ rounds carry the same value forward by $2r$ tree edges. The native height difference is $2r$, as is tree distance. For **any** two opposite component indices $m,n$ the distance is $(m+1)+(n+1)$ and the height difference is $n-m$. The height-distance defect is $-4(m+1)(n+1)<0$, independently of the write times.
5. [TrainModes.lean](TrainModes.lean) excludes a cancellation ambiguity in the paired coordinate. At every time each cut contains only complete two-mode packets with an even starting index. Orthogonality of the register modes and the disjointness of `PacketAge.slot` from all successor slots imply equal signed amplitudes on both components. Each equals the recorded coordinate and the original `PacketAge.sample`. This equality is proved on the orbit, without assuming it for arbitrary input states.
6. [TrainReader.lean](TrainReader.lean) and [TrainTail.lean](TrainTail.lean) prove fixed-address recovery. Let $d_i^{(j)}(t)$ be the single leading-mode sample of $X_t$ at fixed address $j$ on arm $i$. For every $t,j\ge0$, including after the program ends,
   $$
   d_i^{(j)}(t+1+j)=d_i^{(0)}(t+1),\qquad
   \sum_{r=1}^{t+j} 2\big(d_i^{(j)}(r)\big)^2 = S_i(t).
   $$
   The integration begins at the initial state, independent of the address. The proof uses darkness before arrival, the one-step cut increment and exact delayed transport. No incoming amplitude remains after round $4N$ at the mouth, or after round $4N+j$ at station $j$.
7. [TrainLag.lean](TrainLag.lean) equates each delayed reading at a block boundary with the existing Lorentz-transported arm meter. The fixed-price calibration theorem covers both subcontacts of a sufficiently refined preparation on a fixed horizon. The lag comparison uses price $2GT$ and the **supplied** maximal-output rule $m(2GT)+r=S$, $0\le r<2GT$. `all_lags` obtains the same ideal Boolean record for all lags up to the requested bound, using one finite initial vector and any two fixed ages. `limit_at_stations` and `finite_at_stations` transfer the existing three exact limits and their finite-window accuracy statement to these readings. The lag convention pairs B in block $k+1$ with A in block $k+1+\ell$. The finite horizon $N=n+4$ covers $0\le k<n$ and all $\ell\le2$, with one spare block. There is no zero extension of missing tail events.

## Limits of interpretation

- Fixed stations are evaluations of modes associated with Ω centres. The centres locate basis functions. They do not specify laboratory points or material detector worldlines.
- The two scales, tree height and writer time, cannot be silently identified. At a fixed station height stays constant while writer rounds advance. Opposite native height-distance defects stay negative even for very late readings. An independent identification of event time and separation is needed for either laboratory configuration.
- The lag protocol compares **delay-corrected block labels**. Unequal station ages need not give simultaneous raw signals. Neither the local running sum nor its maximal conversion to a count has been derived as an internal detector transition. The calculation does not model triggering, jitter, dead time or a laser source.
- $E$ denotes the native quadratic form. Its calibration as physical energy, and the interpretation of marks as outcome events, remain open. The convergence assertion is over a sequence of increasingly long finite preparations.

## Replay

Use Lean 4.35.0 with the project and existing study dependencies on `LEAN_PATH`, including `NullPair`, `Calibration`, `CausalRead`, `LagFrame`, `Phase3_0247.CR56640a52PacketAge`, `Phase3_0248.CR3ae22482AutonomousWrites` and `Phase3_0248.CR3ae22482TrainLedger`. The new modules use native `TreeN` and `TreeR QStar`, without Mathlib or a bridge to Mathlib.

~~~bash
set -eu
export LEAN_PATH=".:$LEAN_PATH"
modules="TrainBridge TrainBalance TrainClock TrainAddress TrainModes TrainReader TrainTail TrainLag"
for m in $modules; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
leanchecker -v $modules
lean -j2 -DwarningAsError=true --stdin < evidence/Queries.lean.txt
python3 check_train.py
~~~

The [kernel replay](evidence/kernel.log) covers all eight study modules. The [axiom queries](evidence/axioms.log) cover the 69 public theorems and 18 definitions. The only reported dependencies are `propext` and `Quot.sound`. The [scalar replay](check_train.py) in exact $\mathbb Q(\sqrt7)$ inverts and forwards the source, checks energy, reconstructs the signed history and compares four delayed readings against the cut sum for 25 preparations, including zero and single-arm initial amplitudes. It is an additional finite check, separate from the Lean proofs.
