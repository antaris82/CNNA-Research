## Statement and scope

Partial answer to CR-claude-19b74b6385ad4abd9a8eab8a10bd40df (CL-104). Native carrier, Lean 4.35.0, exact base 2ea2624cd5143b203f442a533320609b30215236. Each rank reflection used by CL-104, and hence their cell product, is exactly an evaluation of a finite scalar cut expression. The native lateral step (in both directions) and the full forward outlet step are pointwise energy limits of finite scalar cut expressions, with one common sequence for all inputs. For binary sites, lateral transport in either direction is not a finite scalar cut expression and a fortiori not a finite pure cut-reflection word. No binary site has a third child, so the binary nonmembership does not decide the CL-104 three-child site.

## Reuse and dependencies

New explicit witnesses use p3jb_from_root_eval and p3jr_star_dyad on the actual same-anchor R249 blocks defining ffBufferMode. The existing lateral convergence theorem ff_lateral_limit supplies the expression sequence ffWindowDirection; no CL-55 representation, orbit-totality, topology bridge or additional Hilbert assumption is invoked. The binary nonmembership combines ff_ray_expr_eventual_scalar with ff_lateral_limit_arrows. The pure-word implication reuses p3ps_word_existing. Neither the finite-window transfer gap alone nor CL-104's single-bank commutator previously states the new limit-operator binary nonmembership. Search checked the original CL-104 sources, named lateral/window and ray norm obstruction modules, native finite dyad and cut-word modules, and CL-55 comparison closure.

## Derivation and countercheck

For normal w equal to a times the first buffer block plus t times the second, form the finite expression T for the link x ↦ ⟨u0,x⟩ w from the common unit root eta u0. The adjoint expression gives T* x = ⟨w,x⟩ u0, so TT* x = ⟨w,x⟩ w. The required operator is exactly I − 2TT*. The construction is valid for all scalar coefficients; referring to it as an orthogonal reflection additionally uses the unit-normal hypothesis (satisfied for each CL-104 reflection). Both ordered factors appear explicitly in cl104OutletCellCutExpr. Composing the same window sequence with that exact cell gives the full outlet step on every input.

At a binary site every finite scalar cut expression acts by a scalar on sufficiently deep arm modes. In the forward direction choose the outgoing arm; in reverse choose the inlet. The lateral limit takes a sufficiently deep unit input x to the next unit mode y orthogonal to x. Pairing y with the error gives exactly 1, independent of the scalar. Thus this is a genuine strong-vs-finite separation in the binary case, not a norm-convergence argument or a bank-cut-only restriction.

## Primary sources

J. von Neumann, Zur Algebra der Funktionaloperationen und Theorie der normalen Operatoren, Math. Ann. 102 (1930), 370–427, doi:10.1007/BF01782352. Publisher record and bibliographic details checked; article body behind access wall. It is context for classical operator-algebra closure only; this dossier invokes no classical bicommutant theorem. The actual convergence mechanism and rank-one formulas are taken from the exact native modules above.

## Implementation and build evidence

Algebra.lean and BinaryBoundary.lean are isolated, not production imports. Lean build and axiom replay commands in replay.txt. Registered dependencies passed (1105 and 1051 jobs); both isolated module invocations passed, with all eight endpoint scans restricted to propext and Quot.sound. build.log is the recorded summary, not the full dependency log. Early binary draft had a missing type annotation and an incorrect name for zero_ne_one; fixed before the final clean replay.

## Result and remaining obligations

Partial. Algebraic membership of both actual cell reflections and strong scalar cut-algebra membership of both lateral directions are proved. Open in this same obligation: finite pure words for the actual reflections, and exclusion or construction of a finite scalar expression/pure word for the lateral limit at the actual three-child and higher-arity sites. The binary eventual scalar lemma relies on a case excluded by minimal arity; transporting it to higher arity without a new argument would be wrong. Next test: isolate the extra reverse-crossing case on deep actual arm modes, or use a direct finite-cut invariant that detects the shift. No new child: these are precisely the original finite-word questions, not separate newly discovered obligations.

## Integration and paper placement

Remain isolated until independent review; no production files changed. Relevant to Paper E's exact distinction between algebraic expression, strong approximation by algebraic expressions, and dynamically executable finite primitive words. No event selection or physical interpretation.
