# What does one completed world determine?

Research checkpoint under CR-chatgpt-0b25114c288743cb8e069f09fec94356. For the GF1–GF5 source map and the earlier fixed-cut comparison see [GF_FEEDBACK.md](GF_FEEDBACK.md). For exact revisions and checks see [REPORT.md](REPORT.md).

## Three logically different questions

Given a response law and a complete state, one can compute a signed preference. A regional observer may lose that preference. A third question is whether the world actually executes the preferred step. Below we prove results about the first two questions and isolate the assumption in the third. In particular the existence of carriers at other arities or depths supplies no ordering of the moves.

All stars below live in the same named Haar energy completion at an arbitrary native base p and permissible child i of the reference arity. The static tree remains acyclic. The finite cycles are response orbits of operators on that completion. The index of a trim, a transport tick, a history length and the age of a read are separate variables. No conversion to seconds is used.

## A decision bound for the actual competing moves

Use the joined steps U = W0 p and V = W1 p i, the latter rebased at the child. Let M be JoinedMean.keep, C the signed CL-228 contrast memory and K(x) the conflict cost ||Cx||². The score for the next move is

$$
g(x)=K(Vx)-K(Ux)=\|MUx\|^2-\|MVx\|^2.
$$

[SignedResponseRead](SignedResponseRead.lean) recovers this from Mx and Cx. The published CL-237 counterexample shows that Mx, total energy and current cost cannot suffice. Keeping the same regional data and changing the hidden preparation is a test of identifiability. It is not a test of successive cuts of one world.

[PreferenceMargin](PreferenceMargin.lean) and [StrictHistory](StrictHistory.lean) address the latter question. For either prospective move F, projection self-adjointness gives

$$
\|MFx\|^2-\|MFy\|^2
=\langle MFx,Fx-Fy\rangle+\langle MFy,Fx-Fy\rangle.
$$

Projection contraction and the Haar Cauchy–Schwarz bound give at most $(\|x\|+\|y\|)\|x-y\|$ in absolute value. Both prospective moves preserve the pairing. For every common finite word w in U,V, including the empty word,

$$
 |g(wx)-g(wy)|\leq \eta(x,y),\qquad
 \eta(x,y)=2(\|x\|+\|y\|)\|x-y\|.
$$

No factor growing with word length appears. The admissibility predicate valid is relational. In Alternate.execute the tail executes first. False denotes the parent when g is positive and true denotes the child when g is negative. Theorem rule proves the zero-margin test equivalent to strict preference by K. It does not impose a choice at ties or implement an order oracle on constructive reals.

Take y = InfiniteBlocks.trim p c x d of the very same x. If each prescribed step on x has the correct sign and exceeds the above margin in magnitude, cut_history proves that this entire word is strictly admissible on y and is its **only** strictly admissible word of that length. The proof transports admissibility inductively before invoking uniqueness. It never assumes both runs will keep making the same choice. Zero cost difference is a real obstruction. Theorem need_margin applies the native positive-cost tie to exclude both strict first moves. This says nothing against possible other laws that resolve a tie.

The norm of the omitted part tends to zero by small_error. Thus a fixed finite history with a positive lower bound on its strict gaps is eventually protected, by the displayed estimate and boundedness of the trimmed norms. This last limiting interpretation is a mathematical corollary. The native certificate takes an explicit margin on the chosen cut. A shrinking sequence of gaps need not give a single protecting depth for infinite time. The sign rule itself remains a hypothesis on the physical execution.

## One observed switch fixes the comparisons on both sides

[SwitchPreference](SwitchPreference.lean) connects the score to CL-234. Keep p and i fixed throughout. Let w be any **known common prior word** and put $a=wx$, $b=wy$. The observation window is either

$$
 (Ma,MUa,MVUa)\quad\text{or}\quad (Ma,MVa,MUVa).
$$

Compare like orders and complete projected vectors at all three times. The theorem sufficient says that equality of one such window between a and b is equivalent to $Mvx=Mvy$ for **every** finite word v from the original x,y, including the empty word. CL234SwitchFutureEquivalence gives the unshifted equivalence. The additional step is reversibility of indistinguishability through any common history. Each generator has sixth power equal to the identity, so five more copies undo a single step on the domain of the relation. Induction removes the whole prefix.

Now compare the two next projected energies after every v. The counters for the possible next steps are available as words with one more letter. Theorem retrospective proves equality of all signed gaps, equivalence of validity for every margin and equality of any two strictly admissible histories of the same length across the two preparations. In particular the earlier gaps can be identified in this sense even when the informative switch is observed much later. Neither the common word nor the observed switch needs to have been selected by the cost rule for the equality of gaps.

This is exact determination on equivalence classes. It does not construct an inverse algorithm from noisy records. It does not reconstruct the hidden vector, establish existence of a strict path, or show that a switch must occur. The order and common prefix are part of the information. Three scalar intensities are not the three projected vectors. CL234Switch.no_prediction warns against replacing a switch by arbitrary waiting on one generator, even with access to the energy, for the distinct problem of predicting the next projected state up to sign.

## A local permutation action and its failure to close

Let R be Interleave.lost, a hidden response packet. Write H for StarResonance.childMirror of the first star, a reflection entering U. H and the full neighboring V are different operators. On R we have $U^3R=R$ and $VR=-R$. Define

$$
 A=UR-U^2R,\quad B=U^2R-R,\quad C_0=R-UR.
$$

These differences sum to zero. [StarTriangle](StarTriangle.lean) proves distinctness and the two actions

| Input | U | H | Shared read L |
|---|---|---|---|
| A | B | A | 2s |
| B | C₀ | C₀ | −s |
| C₀ | A | B | −s |

Here L is Interleave.reading through the shared projection D1. The native calibration in CL227Interleave gives $32s=-1$. Thus $L(UHB)=-1/16$ while $L(HUB)=1/32$. These numbers are arithmetic consequences of contrasts, rotate, reflect and calibrated. Native order_visible proves their inequality. This read is sensitive to the order although H by itself leaves L unchanged.

The restrictions exhibit the identity, a transposition and a three-cycle. They generate six permutations of these three labels. In particular, the commutator $UHU^{-1}H^{-1}$ restricts to $U^2$ on the triple, by the displayed action. This finite consequence and the two-input control in order_controls.py concern that action only. The three trace classes in the earlier nine-label matching experiment require a separate transfer map. No such map is assumed.

[ChildEscape](ChildEscape.lean) and [JoinedTriangles](JoinedTriangles.lean) show more. The second exact cycle A, VA, V²A is nondegenerate. H interchanges its last two entries. For all native real coefficients a,b,c,

$$
 VA,\ V^2A\notin \operatorname{span}_{\mathbb R}\{A,B,C_0\}.
$$

Indeed both pair to zero with R. Inside the first span that condition forces the last two coefficients to agree, hence H fixes the vector. The two exchanged child images are distinct. This is a failure of invariance of the first carrier under V even when arbitrary coefficients are allowed. It gives no claim about the dimension of the entire invariant closure.

[OrbitQuarter](OrbitQuarter.lean) uses the already normalized HaarScreen.root, with $3\rho^2=1$. Set $J_W=\rho(W-W^2)$. The identities $J_U^2 A=-A$ and $J_V^2(A-VA)=-(A-VA)$ are proved on the indicated inputs. Further, $J_V A$ is nonzero, odd under H and outside the first span. We do not assume $J_V^2 A=-A$. A local phase formula on one orbit is insufficient to identify a unique global complex structure.

[WordTransport](WordTransport.lean) proves two separate obstructions. Every word in the **tripled** shared moves U³,V³ squares to the identity, so none can cycle A,B,C₀. Also, any encoding intertwining U,H with two fixed commuting maps and decoding the exact shared read on every state would identify the two order tests, a contradiction. This includes fixed multiplication by two scalar Cayley phases. It leaves room for noncommuting, conjugating, state-dependent or history-dependent actions.

## The infinite inlet and two distinct response laws

For the resting contact use the actual signed inlet $f_j=\mathrm{pilot}(x)\,\mathrm{feed}(x,j+1)$ after the initial slot. Write $T(f)=(1-f^2+2if)/(1+f^2)$ as notation for the native pair of real coordinates. For the full and trimmed meters at step $d+j+1$, [InletTail](InletTail.lean) proves at unit initial radius

$$
 \|z_{d+j+1}(x)-z_{d+j+1}(x_d)\|^2
 =\left|\prod_{l=d}^{d+j-1}T(f_l)-1\right|^2.
$$

The earlier prefix agrees. Uniform stability over all future readings and all sufficiently late cuts is equivalent to uniform smallness of these product tails, including j = 0. No condition on the pilot is needed for this identity. A unit pilot and bounded second inlet moment suffice by the earlier UniformMeter bound.

[PairedTail](PairedTail.lean) proves the ordinary signed Cauchy bound and meter stability at unit pilot and unit radius under $f_{2n+1}=-f_{2n}$ for every n. The two endpoint fragments at arbitrary cuts are controlled, including cuts inside pairs. The ordinary sum is not the exact finite rotation. The rational block (1,1,−2) has sum zero and turn (3/5,4/5). The general convergence criterion for a signed scalar series in GF_FEEDBACK remains analytical.

[LateQuarter](LateQuarter.lean) strengthens the use of CL-315 Sparse.fixed_finite_moment. For each site and contact parameter there exists **one** x of unit pilot and meter, with conserved total energy and joint inlet charge plus first moment bounded by 4, such that for every precision k and start N there are d ≥ N and a later block length j with

$$
 \|x-x_d\|^2\leq\varepsilon_k,\qquad
 \prod T(f_l)=i,\qquad \|z_{d+j+1}(x)-z_{d+j+1}(x_d)\|^2=2.
$$

The phase change uses a loaded meter. It is not energy creation by an arbitrarily weak source. No changing exterior is allowed as k,N vary. The quantifiers do not promise a quarter turn at every cut or within a fixed waiting time.

For exactly this initial state and its same cuts, WordTransport.same_world proves uniform norm approximation for any common distance-preserving flow followed by any common finite word in U,V. The supplemental [CellComparison](support/CellComparison.lean.txt) instantiates the result with Phase3_0268.CellGlobalOrbit.run using its actual two unit rotation coordinates and run_distance. The uniform estimate holds for every time n and word w. WordTransport.certified protects unit-probe thresholds. This compares two laws on the same initial world. It does not turn them into one simultaneous trajectory, nor does the nonlinear quarter turn establish a flip of the star preference.

## Next discriminating test

1. On a specified actual response trajectory record the signed cost gap before each realized parent or child step. Test agreement with the strict cheaper step, with ties left visible. Preserve both clocks and the full exterior.
2. At each cut distinguish lack of sign certification from an observed sign reversal. Compare the measured gap to the exact margin. A violation of the proposed sign rule at a certified gap would refute that rule for the trajectory.
3. Compute the invariant closure generated by U and V from the shared A. Test the transport of edge differences before identifying any matching class. The proven escape forbids simply reusing the first plane for V.
4. For the same mode and preparation, compare independently debited energy and phase at fixed occupation. No gauge field, photon, gluon, charged excitation, mass term, frequency-energy constant or unique law follows just from the two triples.

The rooted finite charts in these tests are reductions of completed carriers. No theorem here derives which arity, site, orientation or execution schedule is realized in the full world.
