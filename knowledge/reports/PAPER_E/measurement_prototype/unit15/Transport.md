# A reversible splitter inside the live apparatus

All declarations below are in `CNNA.PaperEUnit.Transport`. The inputs are the
existing source site and the propagation setup on the same Ω completion.
The coefficients, signs, source frame, receiver frame and residual amplitude
are taken from the live apparatus. The extension to occupied auxiliary inputs
is a choice of reversible implementation. The observed one-input transfer
alone does not determine it uniquely.

## Signed transfer

Let \(H\) be the real Ω energy completion and \(C\) its two-coordinate
mode space. Write \(S(x,y)=(y,x)\). For a source mode \(v\), `signs`
evaluates the two existing calls to `writePair` using `all_writes`.
The actual emissions and the remaining channel are

\[
   Fv = c^3 S v,\quad Lv=-c S v,\quad Rv=dv,\qquad
   c=-3/4,\quad d=\sqrt{1-\mathrm{weight}}.
\]

The existing `site_c`, `weight_exact` and `split_cost` give
\(c^6=729/4096\), \(c^2=2304/4096\) and
\(d^2=1063/4096\). The sign of the first pulse matters.
`split_pair` shows that for all \(v,w\),
\( Fv\cdot Fw+Lv\cdot Lw+Rv\cdot Rw=v\cdot w\).

## One orthogonal involution

`Ports` consists of four actual copies of \(H\) with their sum pairing.
Let \(P\) embed the source head in its two lateral modes and \(Q\) embed
a two-coordinate value in the distinguished cell via `atom`.
Their adjoints are `tape` at zero and `cell` at the source location.
For \(X=(x,e,l,h)\), define

\[
 Dv=(-Pv,QFv,QLv,QRv),\qquad
 A X=P^*x-FQ^*e-LQ^*l-RQ^*h.
\]

`change_pair` and `change_test` prove \(D^*D=2I\) and \(A=-D^*\).
Thus `gate` is the fixed reflection
\[
                 G X=X+D A X=(I-DD^*)X.
\]
`additive`, `homogeneous`, `adjoint`, `inverse` and `isometry`
hold on **all** four input fields, including occupied auxiliary ports.
In particular \(G^2=I\) and \(\langle GX,GY\rangle=\langle X,Y\rangle\).
The proof uses cross-pairings throughout.

## Replacement in the trajectory

The live inputs are \((x,0,0,h)\), where \(x\) is the post-`tick`
source field and \(h\) is the advanced residual field. Only its origin
must be empty, \(Q^*h=0\). The rest of \(h\) may be occupied.
`on_dark` then yields, with \(v=P^*x\),

\[
         G(x,0,0,h)=(x-Pv,QFv,QLv,h+QRv).
\]

`spare_empty` derives the required vacancy at every step of `whole`.
`actual` and `rewind_actual` identify the four output fields in the
next apparatus state and recover the four input fields.
`patched` computes the new source head, both delay-line heads and the
entire residual field by this single gate. It keeps the original driver
shift, delay-line propagation, launch and receiver update.
`coincide` proves one-step equality under the vacancy condition.
`orbit` proves equality of the **entire apparatus state at every time**
from `prepareAll`, for every machine, lateral site, gain, train length
and delay parameter of the original definition. No condition on record
completion or timing margins is needed.

This proves reversibility of the splitter layer. The availability of empty
auxiliary inputs at successive uses, the source tick, the propagation of
occupied delay lines past their ends and detector updates are separate
questions for a closed reversible realization of the entire instrument.
The pilot contact inside `PaperEPilot.tick` precedes this reflection.
The receiver contacts follow their own update. They are retained verbatim
and their reversibility does not follow from the splitter calculation.
`rewind_actual` recovers the post-pilot fields only. Empty ports denote zero
fields. A particle interpretation and a microscopic derivation of the
detector law remain open.

## Complex structure and a negative control

`port_turn` identifies \(J(x,y)=(-y,x)\) with the existing
`PaperERotor.J` on its plane through the existing extraction map.
The signal channels contain the coordinate swap \(S\).
`rev_turn` transports this same action to their output frames,
\(SJS=-J\). `axes` proves the intertwining equations for all three
outgoing maps.

The source head uses the ordered real axes `ffLateralOut` for
`c.g.first` and `c.g.second` at depth one. All three output copies use
the ordered real `right`, `left` modes at `r.z`. Identifying the first
and second coordinates of the source head with the existing ordered
rotor plane is an explicit choice of chart. No equality of the ambient
operators on the two different frames is assumed. The swap is fixed by
the derived transfer formulas and is also the coordinate action of
`PaperERotor.diagonal_plane`. Once the source chart and the requirement
of a separate intertwiner on each output plane are fixed, the signs
of the quarter turns are forced. Indeed, \(J_F F=FJ\) gives
\(J_F=SJS\) since \(c^3\ne0\). Likewise \(J_L=SJS\) and
\(J_R=J\) because \(-c\ne0\) and \(d>0\). This last uniqueness
observation is elementary algebra. Lean verifies the intertwining
identities and the explicit failure of identical orientations below.

The active sector consists of \((Pt,Qe,Ql,Qh)\) with arbitrary
\(t,e,l,h\in C\). There the action \(J_{\rm act}\) in the four charts
is \((J,SJS,SJS,J)\). Theorems `criterion`, `active_add`, `active_scale`,
`spin_internal`, `spin_skew` and `quarter_metric` establish its domain,
linearity and metric properties. `complex_unitary` proves that \(G\)
preserves this sector, commutes with the action, is its own inverse and
preserves the Hermitian pairing
\(\langle X,Y\rangle+i\langle J_{\rm act}X,Y\rangle\).

The auxiliary function `spin` satisfies \(\mathrm{spin}^2 X=-X\)
**exactly** on the active sector. A global complex structure on the
existing carrier would still have to be identified independently.
`commute` gives a sufficient criterion for any candidate skew action
\(J'\) on all four fields, namely \(J'Dv=D Jv\) for every \(v\).
Conversely, `no_equal_orientation` rules out commuting actions that
rotate pure input modes by \(J\) and read the late output by the same
untransported \(J\) on every field. The unit input \((1,0)\) already
separates the two orientations.

## Reading and replay

1. `Unit15TSign`, `Unit15TCarrier`, `Unit15TGate` establish the real operator.
2. `Unit15TLive`, `Unit15TPatch` prove the actual trajectory replacement.
3. `Unit15TAngle`, `Unit15TComplex`, `Unit15TSector`, `Unit15TAxis`
   establish the complex restriction and its orientation test.

The two terminal imports are `Unit15TPatch` and `Unit15TAxis`.
