# Legacy drafts for Paper E and geometric feedback

[LEGACY_DRAFT_MAP.tsv](LEGACY_DRAFT_MAP.tsv) lists all 121 public theorems from the 23 draft files present at `fcfa0ab7754f898dc3fe22afba1829be82636fbe`. The two roots are `knowledge/reports/PAPER_E_CANDIDATES/` and `knowledge/reports/GEOMETRIC_FEEDBACK_CANDIDATES/`. This baseline intentionally excludes later additions to those directories. Each row gives the source path and line, the closest integrated declarations with their own paths and lines, the review route and a statement-level qualification. Paths start at the repository root.

The apparent deficit of 90 came from looking at native names alone. Of the 121 public declarations, 31 retain the name in native sources and another 13 retain it in comparison sources. The latter are four common-clock results (CL-94), five sibling-beat results (CL-95) and four continuum access results (CL-98). The remaining **77 different names** include straightforward renamings, specializations, old algebraic aids and claims whose intended application still needs proof.

## What the evidence supports

| Relation | Rows | Interpretation for a reviewer |
|---|---:|---|
| `same` | 43 | Same name and statement text up to whitespace at the declaration header. Check the indicated module for definitions and scope. |
| `rename` | 17 | Matching statement after renaming the theorem and, in two cases, bound variables. |
| `stronger` | 2 | Production requires less. The lag theorem retained its name and discharges separation internally. The selector obstruction needs equivariance only at the fixed point. |
| `transport` | 31 | A specific substitution, projection, expansion or deduction is identified. The indicated statement can serve as the source for that step. No new Lean proof of the transport is certified here. |
| `internal` | 4 | A matching or reassociated calculation is private. Cite the public endpoint. |
| `context` | 15 | The integrated result has a related use or a narrower domain. The full draft claim is uncredited. Keep it as a source for a future proof only if that generality is used. |
| `open` | 9 | Ingredients of two outstanding applications. This tag refers to the application, even where an isolated polynomial or scalar proof already occurs in the draft. |

The table is a source review. It grants no profile release, review receipt, candidate seal or new build status. `route` identifies where to review or reuse a result. A route can cite an older dependency or a later use and does not assert which change introduced each line. Comparison results retain their dependency boundary. The 11 private draft helpers in ComplementaryCounter, SiblingBeat and SiblingCoupling are excluded from the public count. Definitions such as the option-valued scan are included in the reasoning below, outside the theorem count.

To reproduce the inventory, list the tracked files ending in `Draft.lean` recursively under the two roots at the pinned revision. Keep top-level public theorem and lemma headers, excluding private declarations. Compare bare theorem identifiers against production Lean files, excluding reports, candidate copies and generated outputs. Read matching headers with notation and local definitions in scope. For the other rows, follow the explicit changes of variables or limitations in the final column. Source matching and mathematical transfer are distinct from checking that a new Lean wrapper elaborates.

## Reuse by subject

* **Registers and locality.** CL-90–93 supply the native layer, counts, histories and sibling couplings. CL-96–97 give the specified native factorization and locality tests. Preserve the observed map, domain and quantifiers. CL-94, CL-95 and CL-98 supply comparison statements about clocks, beats and continuum access. If a reader only needs a limit, state that limit and its regime locally and refer to its comparison proof. A native list implementation does not move an asymptotic theorem out of the comparison package.
* **Residuals, complements and rank.** The CL-99 residual identities and CL-100 fixed-point obstruction are distinct. CL-102 gives the deleted coefficient and balanced complement. CL-103 supplies the exterior read, scale and Gram conclusions. Eleven declarations in the latter group reduce to the prefix change `ff_ew_` to `c103_`. Use the integrated names and retain the list conditions. CL-105 supplies the positive-budget support and threshold lemmas. A positive total alone gives no exclusive support.
* **Outlet and phase.** CL-104 preserves the outlet step with separation phrased on indices and old slots phrased as successors. CL-106 supplies the cross product, common-unit invariance and two-snapshot determinant under unit rotations. The unrestricted four-vector polynomial remains an auxiliary identity. CL-108 gives the mirror square with a factor four. CL-109 gives the protected packet pairings, total and actual cut energies. These are native operations even though an old filename contains “Bridge”.
* **Trace arithmetic.** Four scalar certificates occur in the integrated `CR1aefTrace` module, and the coordinate norm identity already occurs in `G637HaarRotationCoordinates`. Preserve the distinction between `cr1aef_no_positive_return` (first component differs from one at positive powers) and `c109_no_finite_mirror` (unequal squared components of the actual adjacent coordinates at all finite powers). Neither certifies the draft's full arbitrary-rotation statement. The generic divisibility route is unnecessary for citing the actual endpoint.
* **Geometric feedback.** CL-110 treats the Green pairing, finite mixtures and dipole distance. A two-site specialization must keep both list occurrences or handle coincident sites separately. CL-111 pairs the pulled contrast with the actual axes. Swapping both orthogonal axes preserves the vector even though the scalar bias changes sign. CL-112 gives the sign mixture. CL-113 requires the operator solve and denominator hypotheses for the inverse update. CL-114 gives the Ritz chart and the unit tangent norm. Preserve the unit condition when citing that norm. These five topics form a family of feedback results. A directory label alone does not assign that family to Paper F.

## Two obligations left by the joint-limit proposal

The source is `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-JOINT-LIMIT-LOGIC/`, especially `REPORT.md` §§1–4, `JointClockDraft.lean` and `JointLimitLogicDraft.lean`. The two drafts contain 16 public theorems. Seven rows give direct scalar reuse routes. The other nine identify ingredients for the two applications. The two applications require full integration and verification.

### CL-176 · Shared clock and actual preparations (Paper E)

Keep the known axis result and the proposed family separate. In `C109Main.lean`, `c109_doubled_clock` supplies the uncrossed index k and the first crossed index k+1, with k+1 bounded by P. Its direct left-energy upper bound by D is at **k+1** for the axis input (1,0). The additional pair of inequalities rules out both adjacent energies exceeding the stated threshold. It does not choose the preceding index for arbitrary chart input (1,t). In `C109Feeder.lean`, `c109_feeder_register_energies` gives both cut energies for general coordinates on the same binary site. Use it after proving the actual chart transport.

[CL176SharedClockDraft.lean](CL176SharedClockDraft.lean) uses the existing rational test on the trace. The finite scan reuses that recurrence directly. This removes the need to identify the older, separate option-valued state recurrence with the trace. The theorem `clock_exists` gives the last uncrossed index and its successor bound. For a fixed admissible binary site and child, `shared_preparation` puts the clock witness outside the quantifiers for the stream and both horizons. Both cuts read one evolved, fed and protected vector. For input (1,t_P) both energies are strictly positive and sum to 1+t_P².

Set P=b+2, λ=(P−1)/P³, C=1−8λ(1−λ), D=1−C². Write (x,y) for the doubled axis coordinates at k, U=x+y and V=x−y. The draft proves 0<U≤V. The next step has nonpositive coordinate sum, so CU≤(−σ)V where σ is the signed second coordinate of the doubled tick. Using C²+σ²=1 and U²+V²=2, `pre_bound` proves U²≤2D. The perturbed amplitudes before packet normalization are U+tV and V−tU. The complementary square identity bounds the factor U(1−t²)+2tV in the left error. For the actual left cut L, `finite_error` proves **(L−t²)² ≤ D(1+t²)²** at the finite parameter, without division. This controls the error from the angle. The change in parameter still needs its own estimate.

Now take t_P=eps(1)·markovSeq(s,P) and t=ofQ(eps(1))·markovReal(s). Prove the prefix modulus and use the Lipschitz bound for t²/(1+t²) on [0,1/2]. The proposed normalized error is 4/P+2^−(P+1). The unnormalized energy target is (t²,1). The arities share scalar coordinates. No common Hilbert vector across these carriers or autonomous activation of the clock is assumed.

### CL-177 · Exact support versus a dominant label (Paper B, scalar criterion for use in E)

The 2026-12-14 draft's left and right taps take **separate** zero-tick inputs (t,0) and (1,0). Their values t² and 1 are a convenient scalar representation. Identify them with the limits in CL-176 before making a statement about one actual preparation. [CL177LimitSupportDraft.lean](CL177LimitSupportDraft.lean) works directly with the scalar ledger (t²,1). It proves the zero case by the all-false sequence predicate and the positive case by a witnessed true bit. On this family Exclusive means zero left and positive right, and Dual means positive left and positive right. The draft proves the following three universal equivalences.

| Proposition for all streams | Target equivalence |
|---|---|
| Exclusive or Dual | LPO |
| Exclusive or ¬Exclusive | WLPO |
| ¬Exclusive implies Dual | Markov's principle |

The exact support decision has a delayed-hit obstruction for each fixed prefix even though the limiting right weight is at least 4/5. Distinguish that obstruction from an approximate dominant-label test. A finite stage can favor the other side. At P=2, k=0 and t_P=1/2 the left weight is **9/10**. A finite right-dominance estimate therefore needs an arity condition, such as the proposed P≥16. No Type-valued decision procedure, general physical law or random-outcome assertion follows from the propositional equivalences.

B takes the scalar pair (t²,1) and the stream parameter as given and states the logical test. E introduces the clock and site hypotheses. Apply B in E only after identifying the two actual limiting scalar reads under the same schedule. Keep equation references tied to the final manuscript labels once those exist.

## Native draft replay

The drafts contain 22 public theorems and eight public definitions in `LocalStar.Rootless.CL176` and `LocalStar.Rootless.CL177`. Both built independently with Lean 4.35.0 using the native cached imports and a local build of C109Main, CL101Spectral, FoilEnergyNative and FoilDecisionTransfer. The joint import also passed. [Audit.lean.txt](replay/Audit.lean.txt) checks all 30 public declarations. The [axiom log](replay/axioms.log) records 12 with Quot.sound alone and 18 with propext and Quot.sound. Run `lake env python3 knowledge/reports/EF_WORKFLOW_2026-12-19/legacy/replay/replay.py` from the repository root with the two imported modules built. This local replay does not replace host integration or independent verification.

The arithmetic scan is proved for every admissible arity. Separate direct kernel reductions of the concrete rational traces for P=2,3 did not complete within the test resources. The zero-index conclusions for these two arities below have exact finite controls only. The remaining review includes those explicit reductions or an alternative symbolic proof, the convergence and normalized prefix estimate, the finite dominance threshold and the identification of the limiting register family.

## Independent finite controls

The following Python code ran with exact rational arithmetic for 42 arities and nine first-hit scenarios per arity, including the all-false and delayed cases. All 378 cases passed. The sign function evaluates a+b√D by squaring only after checking signs. The controls cover the scalar model only. They neither execute Lean nor certify the chart or register transfer. The P=2 sign test would detect replacing the pre-crossing point by its successor.

```python
from fractions import Fraction as Q
def sgn(a,b,d):
    if b<0: return -sgn(-a,-b,d)
    if a>=0: return int(a>0 or b>0)
    return (d*b*b>a*a)-(d*b*b<a*a)
count=0
for P in [*range(2,41),64,127,128]:
    lam=Q(P-1,P**3)
    c=1-8*lam*(1-lam)
    d=1-c*c
    x,y=Q(1),Q(0)
    for k in range(P):
        assert x*x+d*y*y==1 and x>0 and y>=0 and x*x>d*y*y
        X,Y=c*x-d*y,x+c*y
        if X*X<d*Y*Y: break
        x,y=X,Y
    else: raise AssertionError('fuel')
    if P<=3: assert k==0
    if P==2: assert sgn(X,-Y,d)<0 and sgn(x,-y,d)>0
    for hit in [None,0,1,2,3,4,5,6,P+1]:
        t=Q(0) if hit is None else Q(1,2**(hit+1))
        T=Q(0) if hit is None or hit>P else t
        a,b=(1+T)*x,(T-1)*y
        e,f=(1-T)*x,(1+T)*y
        assert sgn(a,b,d)>0 and sgn(e,f,d)>0
        assert a*a+d*b*b+e*e+d*f*f==2*(1+T*T) and a*b+e*f==0
        A,B=(a*a+d*b*b)/(2*(1+T*T)),a*b/(1+T*T)
        delta=A-t*t/(1+t*t)
        err=Q(4,P)+Q(1,2**(P+1))
        assert sgn(err-delta,-B,d)>=0 and sgn(err+delta,B,d)>=0
        if P>=16: assert sgn(Q(9,20)-A,-B,d)>=0
        if P==2 and hit==0: assert sgn(A-Q(9,10),B,d)==0
        count+=1
print(count)
```
