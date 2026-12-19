# Can an average replace two competing responses?

[MeanResponseDraft.lean](MeanResponseDraft.lean) works on the named real Ω energy completion at any fixed pin. New declarations have the prefix `LocalStar.Rootless.MeanResponse.`. The two vectors can be outputs of different words on the same input. Averaging their amplitudes is a proposed operation. No native rule requiring that operation is assumed.

## Energy and the omitted variable

For any two outputs $x,y$ and real weights $a+b=1$, let $m=ax+by$ and $d=x-y$. The native pairing $B$ gives $E(x)=B(x,x)$. Three identities hold without any sign assumptions on the weights.

$$
x=m+bd,\qquad y=m-ad,\qquad
E(m)+ab E(d)=aE(x)+bE(y).
$$

The first two are `recover_first` and `recover_second`. The last is `budget`. It follows by pairing the first identity against $ax$, the second against $by$ and adding. The weighted average of the two energies and the energy of the averaged vector differ by a fully specified term.

| Formal result | Scope |
| --- | --- |
| `convex_bound` | Nonnegative weights bound the energy of the mean by the weighted energies. |
| `output_budget`, `exact_iff` | If both outputs have energy $e$ and both weights are nonzero, the mean has energy $e$ exactly when the two outputs coincide. |
| `strict_loss` | Strictly positive weights and a strictly positive energy of the difference imply $E(m)<e$. The constructive proof keeps positivity distinct from inequality to zero. |
| `rigid` | For two maps preserving input energy separately, their fixed weighted mean preserves energy on every input exactly when the two maps agree pointwise. Both weights must be nonzero. No linearity assumption is needed. |
| `swap_iff_half` | For even one pair $x\ne y$, keeping the weights fixed and requiring the same mean after exchanging the two outputs forces $a=b=1/2$. Conversely those weights give equality. |

At a zero weight the mean simply copies the other output. When $x=y$ every normalized weighting gives the same answer. The equal weighting conclusion requires exchange symmetry. A construction that distinguishes earlier and later roles supplies no such symmetry by default.

## Keeping the difference

For the symmetric choice, set $m=(x+y)/2$ and $h=(x-y)/2$. The results `symmetric_budget`, `symmetric_recovery` and `opposite` prove

$$
E(m)+E(h)=\tfrac12(E(x)+E(y)),\qquad (x,y)=(m+h,m-h),\qquad
(x,-x)\mapsto(0,x).
$$

When $x=f(u)$ and $y=g(u)$ separately preserve the input energy, the two outputs together carry exactly $E(u)$ by `split_isometric_outputs`. The factor of one half matters when regarding the pair as two independent inputs. Their unweighted total energy would be twice the displayed budget. The inverse above recovers both response vectors. It supplies no inverse for an arbitrary energy-preserving map $f$ or $g$.

The stronger identity `contrast_pair` recovers the average of both input pairings. Thus if $f,g$ both preserve the pairing, `paired_outputs` proves that the map taking $u$ to the two outputs $(m,h)$ preserves the input pairing in the direct sum. This is a concrete way to retain the information lost by keeping the mean alone. It does not derive a register, a physically preferred sampling rate, a random choice between branches or a single outcome.

## Distinguishing operations and evidence

Schur elimination instead removes internal variables of a specified response law by solving a boundary problem. For example, `LocalStar.Rootless.omegaMarkedR_centerSchur_exact` (G137) eliminates the center, while `LocalStar.Rootless.omegaChartResponse_schur_diamond` (G404) compares two valid elimination schedules on the same terminal data. Neither theorem licenses exchanging competing response words or averaging their output vectors. A statistical mixture would also need a sampling law.

The native search found the completed-space parallelogram identity in G566. The weighted proof uses the more general bilinear operations and definiteness in G550, G554 and G557–G559, with the half scalar from G283/G487, through the sole direct import `Rootless_Global.G566HaarCommutatorEnergyBound`. The catalogue search also located distinct questions on dynamic Schur reduction (CL-75), an averaged child channel (CL-89) and sibling/record contrasts (CL-107–109). The result here concerns arbitrary output pairs on the real completion.

The isolated draft compiled with Lean 4.35.0 using one worker and passed `leanchecker -v MeanResponseDraft`. This is a local draft check. No candidate adoption, independent review or integrated host result is claimed.
