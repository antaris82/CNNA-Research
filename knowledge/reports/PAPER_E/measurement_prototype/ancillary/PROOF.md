# H11 with hidden prior records

The seven Preloaded modules use the original H11 step, the native transport and the launch of the rotating train. The namespace is **CNNA.PaperEAncillary**. The first import is DotSameInstrumentMix. All statements concern finite supplied benches or limits of such experiments.

## Initial conditions and what the step reads

Fix an arm \(i\), a native ballistic transport, a capture site and a captured train of length \(n\). The source is launched into an initially empty capture bank. Each arm can have its own finite old detector tape \(X_i\), of arbitrary length. A live tape means that each old element belongs to the algebraic span of Ready and aged records. The norms, signs and lamp masses in this span are unrestricted. Each subsequent slot is supplied in Ready. There is no initial positive credit in the capture bank.

* **PreloadedBank.padded_bank** addresses a possible change in the drive. The actual step reads one more bank slot than the current used depth. Starting with \(d\) used elements therefore causes the bank to be read to depth \(t+d\) at tick \(t\). Injection uses only transport modes orthogonal to the old capture modes. The protected shift retains zero in every age \(t+a\). Summing those extra doses gives zero exactly.
* **PreloadedTape.replay** identifies the full bench after \(t\) applications of the original step, starting with \(t+r\) unused pairs. The wire is the original transported state and \(r\) unused pairs remain. The used tape is the recursion in this module, with the old tape as initial value. No extra scalar control is inserted. **qualified_switch** instantiates the capture hypotheses in both transport arrangements.

Let \(P>0\) be the original price, \(K\ge0\), \(KP\ge1\). Write \(Y_t\) for the arm's bank input and \(M_t\) for the total lamp weight of the used elements, including the old ones. Thus \(M_0\ge0\) is computed from actual cell projections. The previous stored weight enters with a minus sign. This type of unknown state is distinct from adding a random positive credit to \(Y_0\).

## Weight and events for a weak source

The protected roll preserves lamp weight on live tapes. Evaluating the fresh element gives **tape_update**,

\[
 M_{t+1}=M_t+\Phi(Kx),\qquad x=Y_{t+1}-(M_t+1)P,\qquad
 \Phi(u)=c(u)(2-c(u)),\quad c(u)=\min(1,\max(0,u)).
\]

If \(Y_0=0\) and \(0\le Y_{t+1}-Y_t\le P\), then **tracking_with_tape** gives

\[
 -M_0P\le Y_t-PM_t\le P.
\]

For the upper bound the inductive hypothesis gives \(x\le P\), hence \(x\le P\Phi(Kx)\). For the lower bound a negative excess yields nothing. Otherwise \(P\Phi(Kx)\le P+x\). The constructive proof excludes a strict violation without testing equality of arbitrary reals. Old cells may already contain complete records. Only fresh releases count here.

For \(T=\mathrm{capacity}(q)\) and \(D=P(256/337)T\), the actual increments are at most \(D\). Under \(D\le P\) and \(KD\le1\), **fresh_gap** gives a fresh lamp weight at most \(1-(1-KD)^2\) at every supplied tick. In particular **dim_preloaded** gives weight at most \(3/4\) if

\[
 0<T\le1,\qquad KPT\le 1/2.
\]

The last two claims use the upper tracking bound alone. A full record has lamp weight one. Neither a full record nor any fresh response strictly above \(3/4\) can then occur.

Let \(A_i(n)\) be the normalized cumulative port weight at the delay-corrected end of the train and \(\Delta M_i(n)=M_{\mathrm{end}}-M_0\). **measured_weight** yields

\[
 \Delta M_i(n)\le A_i(n)\le\Delta M_i(n)+M_0+1.
\]

The native rotation potential bounds \(|A_i(n)-nT/2|\le2T/\sqrt7\). **arm_limit** proves convergence of the new weight per block to \(T/2\) for each fixed old tape and \(D\le P\). Initial weights growing with the test horizon are outside this limit.

**PreloadedDRP.drp_test** takes a finite normalized nonnegative mixture. Gains, delays, launch translations, source coordinates and old tapes may vary together over its support. Every component satisfies the weak-source bounds. A nonzero event count must have a witness, some fresh contact strictly above \(3/4\) in the same arm and run. This necessary condition is deliberately weaker than requiring an exact record. With \(\overline T=\sum_j w_j T_j\),

\[
 \lim_{n\to\infty}\sum_j w_j\,\Delta M_{ij}(n)/n
 =\overline T/2>0,\qquad
 \sum_j w_j(C_{Aj}(n)+C_{Bj}(n))=0\quad\text{for all }n .
\]

In particular the normalized event sum cannot converge to \(\eta\overline T\) for any \(\eta>0\). This already excludes the total-rate normalization for an exhaustive pair of such event channels under the proposed intensity and time identifications. It also excludes any fixed positive proportional detection efficiency over this range. A zero response by itself is homogeneous.

## Testing homogeneity on an extended input domain

**PreloadedOverdrive.eventual_full** uses only the finite slot budget and the port potential. There are four slots per block per arm. At the last contact of block \(b\), with blocks numbered from zero, at most \(4(b+1)+a\) new slots have been touched at delay \(a\). Each adds at most one. For \(T/2>4\), the lower bound \((b+1)T/2-2T/\sqrt7\) eventually exceeds \(M_0+4(b+1)+a+2\). Thus the excess is at least \(P\), and the actual new state equals the age-one record vector by the contact identity. This holds in every longer supplied prefix and in each arm. The weak-source tracking estimate is never applied in this argument.

**PreloadedRay.test_ray** constructs, for every such gain, a positive \(r\) with weak preparation \((r,-r)\). The second preparation \((4,-4)\) on that ray has \(T=16\). **EventSeries** allows nonnegative block counts. A positive count needs a fresh response strictly above \(3/4\) in that prefix, and an actual record at the final contact suffices for at least one count. **no_ray_homogeneity** excludes a common real coefficient \(\eta\) giving limits \(\eta T\) for these two preparations, with the same gain, old tape, geometry and arm. The proof only needs that the bright rate cannot converge to zero. It makes no claim that its limit exists. The bright input exceeds the \(T\le1\) range and tests the mathematical extension of the step into overload. This comparison alone establishes no failure of homogeneity restricted to unsaturated inputs.

## Scope of the DRP comparison

The experiment must identify source intensity with \(T\) up to a fixed factor and time with a fixed block duration. The comparison also needs a stationary source and detector regime in the claimed calibration range. The finite trains, their growing supply and convergence of one response average do not establish stationarity. A missing outcome, an insensitive ray of a single effect, an alternative intensity calibration, other initial wire fields and other unused-cell states need separate analysis. No local physical rule for converting partial lamp weights into events is derived here.

## Dot source check

The five Dot modules from Review 6 are unchanged. The source mixture and bounded shift statements concern empty tapes and source windows respectively. The effect estimates concern the specific Ready and H12 partial vectors of squared norm two and inner product one. For a common positive contraction \(L\) with zero Ready expectation, positivity annihilates the cross term. Evaluating the upper bound on the partial vector minus half of Ready gives the normalized cap \(3/4\). The finite hidden-effect version uses the same convex mixture on both inputs. This cap and the weak-source cap above have different proofs and different observable meanings.

The local checks used Lean 4.35.0 with warnings as errors, kernel replay and an all-declaration axiom scan. No Mathlib adapter enters these modules.

