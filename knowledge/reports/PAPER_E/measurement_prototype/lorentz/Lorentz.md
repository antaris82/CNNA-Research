# The two register components in the native 3+1 Lorentz space

Paper E study, namespace `CNNA.PaperEScreen`. Lean 4.35.0, native `TreeN` and
`TreeR QStar`, without Mathlib. The six modules import the existing
`Phase3_0251.CR270e0dabNullScreen` and `RateRecovery` (which imports `NullPair`).
They add no axiom or field bridge. Independent review of this extension is pending.

## Observations and choices

Let $q_k=(x_k,y_k)$ be the port value recovered from the actual marked
response `journey p q k`. Write $z=c+id=(-3+i\sqrt 7)/4$ for the **existing**
unit rotation and $z_n=z^n$. Complex notation here abbreviates native pairs
and their multiplication. Each block uses its own calibrated register run
with inputs $(x_k,-y_k)$. Its two protected rows give
$$
A_k=Gx_k^2,\quad B_k=Gy_k^2,\quad \tau_k=Gx_ky_k,\qquad
W=A_k+B_k=2G C,\quad C=\tfrac12\|q\|^2,\quad G=3033/2048.
$$
These are `NullPair.coordinates`, `conserved` and `PortBridge.site_gain`
(in `ConcreteRun.lean`). The results hold for
every root $p$, input $q$, starting block and choice of completed storage age
per block. Strict causal signs below require $C>0$. At zero input all readings
vanish. A block index, an age and a laboratory time have distinct meanings.

Two identifications are explicit definitions.

1. `state` places the port coordinates on the quotient screen of
   $h_B=(1,1,0,0)$. `native_step` proves that one marked step acts on
   the quotient by a Lorentz transformation fixing $h_B$ and rotating
   the transverse plane by $z$. `analyzer` recovers all three register
   quantities after **joint** transport of the screen state and analyzer
   axes by any native Lorentz map.
2. `reading` uses the real Stokes coordinates
   $V_k=(W,A_k-B_k,2\tau_k,0)$ with metric $g=(+---)$.
   `read_two` recovers the signed component from $A_k,B_k,B_{k+1}$ via
   `RateRecovery.infer_ok`. This is a quadratic representation of the
   mode data. Its step rotates spatial coordinates 1 and 2 by $z^2$,
   since $(A_k-B_k)+2i\tau_k=G(x_k+iy_k)^2$.
   This action differs from the transverse action above. No intertwining
   of both representations under arbitrary boosts is assumed or proved.

## What the metric determines

`read_null` follows from $A_k B_k=\tau_k^2$. The projection onto the first
two coordinates alone has squared interval $4\tau_k^2$.
`lift_register` embeds the pre-existing `ResponseCone.Boost`, with
$u,v>0$ and $uv=1$, by the axial boost with coefficients
$(u+v)/2,(u-v)/2$. It sends $(A,B)$ to $(uA,vB)$ and preserves $2\tau$.
For $\tau>0$, `positive_rate_frame` transports $(2\tau,0,2\tau,0)$ to
the reading. This is a rest frame only for the axial projection.

For $s_n=\operatorname{Im} z_n$ and any native Lorentz map $L$,
$$
g(LV_k,LV_{k+n})=2s_n^2W^2,\qquad
g(L(V_k-V_{k+n}),L(V_k-V_{k+n}))=-4s_n^2W^2 .
$$
`correlation`, `lag_gap` and `spacelike_lag` use the actual phase orbit.
The strict sign for $n>0$ uses `SeedInvariant.second_ne` on its rational
coefficient of $\sqrt7$. Thus taking these vectors as successive **points**
would make every distinct pair spacelike. Even adjacent readings cannot be
put on one common null ray by any single Lorentz map (`no_fixed_ray`).

The **sum** $X_{k,n}=\sum_{j=0}^{n-1} V_{k+j}$ has a different signature.
For $U_j=(V_{k+j})^1+i(V_{k+j})^2$ the spatial sum telescopes without
division, $d\sum_{j<n}U_j=s_n\bar z z_n U_0$ (`side_sum`). Its modulus,
$X^0=nW$ and $X^3=0$ give `full_interval`,
$$
d^2g(LX,LX)=((nd)^2-s_n^2)W^2,\qquad
0<d^2(n^2W^2-g(LX,LX))\le W^2\quad(n>0,\ C>0).
$$
The second claim is `bounded_defect`. For one block the sum is null.
For at least two blocks and $C>0$ it is timelike since $2d>1$
(`timelike`). These are **metric products of continuous readings**.
They are distinct from the binary coincidence frequencies in Theorem 8.

## Link to the actual meter

For $X=X_{0,n}$, let $h_A=(1,-1,0,0)$ and $h_B=(1,1,0,0)$. Then
`arm_meter` and `clock_decomposition` give
$$
\tfrac12g(LX,Lh_i)=2G\,\mathrm{acc}_i(n)
=2G(tC+\mathrm{offsetRead}_i(n)),\qquad X^0=2W(t+\epsilon).
$$
Here $t$ is an integer and $\epsilon\in\{0,1/2\}$ is
`SyncOmega.timing` evaluated on the initial and final marked responses.
The component $X^0$ refers to the chosen initial frame. It need not
equal $(LX)^0$. The projection formula requires transporting both axes too.

If the meter obeys `LocalGate.Spec`, i.e. $mC+r=\mathrm{acc}_i(n)$ with
$0\le r<C$, then the transported projection has the same count $m$ at
price $W$ and residual $2Gr$. `gate_readout` and `gate_unique` prove this
including uniqueness. They do not derive the detector rule.

## Limits and next tests

- The sums already have an operational role as integrated register data.
  Reading them as displacements would additionally require a position map,
  units, an origin and a dynamical law relating the contacts to successive
  displacements. The spacelike result excludes using the raw $V_k$ as the
  ordered points of a single causal worldline.
- Only a plane of the spatial coordinates is populated in the chosen frame.
  A fourth component, e.g. from independent phase quadratures, would require
  a new register identity. No physical polarization or particle is inferred.
- A spacetime comparison to the experiment requires three separately located
  detector records, time calibration, a herald and the coincidence window.
  The present lag counts refer to block indices. A causal classification of
  the experiment cannot be read off from the metric of these mode data.
- The calibrated block link, the threshold selection and maximal integer
  release remain modelling choices. To remove them one would have to prove
  the source-to-register dynamics and reset law for one coupled apparatus.

## Reproduction

Use the project's Lean 4.35.0 environment with the above two imported
modules and their dependencies already built. Put the study directory
first on `LEAN_PATH`, then run in that directory.

```bash
set -e
export LEAN_PATH=".:${LEAN_PATH}"
mods="ScreenTransport ScreenSeries ScreenRegister ScreenCone ScreenLag ScreenMeter"
for m in $mods; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
leanchecker --verbose $mods
{
  echo 'import ScreenMeter'
  sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms CNNA.PaperEScreen.\1/p' Screen*.lean
} > LorentzAxioms.lean
lean -DwarningAsError=true LorentzAxioms.lean
python3 check_lorentz.py --max-lag 64
```

Author checks passed for all six modules. All 61 public theorem probes used
at most `propext` and `Quot.sound`. Kernel replay is per module against
its imported dependencies. The Python check uses exact rational pairs in
$\mathbb Q(\sqrt7)$ and the four-contact port recurrence, four seeds
(including zero), four offsets and lags 0 through 64. It checks the packet,
metric, boost, projection and meter identities on these finite examples.
The check does not simulate the full completed carrier.

| Lag | $g(V_k,V_{k+n})/W^2$ | Difference squared / $W^2$ | Sum squared / $W^2$ |
|---:|---:|---:|---:|
| 1 | 7/8 | −7/4 | 0 |
| 2 | 63/32 | −63/16 | 7/4 |
| 3 | 175/128 | −175/64 | 119/16 |
