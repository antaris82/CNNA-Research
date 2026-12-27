# Which Ω response selects the critical Haar weight?

Open Paper G research with E and H tests. 27 December 2026. ChatGPT. Claim 72959abf512d4fa8854b0b30c6661a2d. Native source baseline e908d0c53b4b9c0b068eac1cdc44b3fb27c19646. All names below refer to the modules alongside this report or to the pinned source tree.

## The selection result

For a fixed selection of q child terminals, the unit response at their parent is 1/q. This is a theorem for every global free minimizer with the stated terminal values. A second derivation recovers the same number from the energy left beyond the first cut of a nonzero balanced side profile. Both numbers force consistency of the scalar diagonal Haar word moments. The two time-dependent turns do not force equality of all exterior reads. The distinction between these mechanisms matters for any physical interpretation.

### 1. Free response, the signed currents and the infinite remainder

CriticalFree uses G17, G18, G103 and G253. The primitive tree has infinitely many children. Let S be the selected prefix of q children, q at least one. For any global free response V to prescribed terminal values g on S, uniqueness of the variational center gives

$$
 V(p)=q^{-1}\sum_{i\in S} g(p_i).
$$

For the trace with one value x and all other selected values zero, this is x/q. The selected label and the terminal data are explicit. The coefficient is obtained before requiring a Gibbs state or a radial profile. The signed outgoing flux is the center minus the corresponding terminal value. Two such fluxes are equal precisely when their terminal values agree. Kirchhoff balance alone does not force uniform flux. Unselected directions have zero drop for this particular free extension by G253. They cannot in general be discarded from a loaded world.

A stronger consistency check samples one fixed global rational potential U with a common bound E on all its finite edge energies. Take g from U at each successive selection. The new free solution V may depend on the selection. CriticalFree.fixed_world and recover yield

$$
  |U(p)-V(p)|^2 \le E/q
$$

for every primitive node p and every prefix size q. The threshold for any positive squared tolerance is uniform in p. No reconstruction of every component of U from one finite observer is implied. There is no canonical choice of the finite terminal set in this proof.

CriticalSplit proves for arbitrary signed child currents with sum J

$$
 \sum_i j_i^2 = J^2/q + \sum_i (j_i-J/q)^2 .
$$

Equality in the lower bound holds exactly for the constant split. Equal edge costs and the fixed sum matter. The existing G290 and G308 balanced profile attains the bound below each first cylinder, with no division by a possibly vanishing current. After a further word of depth d the signed current is multiplied by q to the power −d. Individual squares pick up the square of this factor. First-cylinder amplitudes can be different and of opposite signs. G355 gives zero refined root sum under its balance hypothesis.

CriticalExterior works with q at least two. Write E for the G300 certified supremum of finite sample energies of this particular side potential, and C(n) for the actual primitive sector edge cut. G265 and G303 give the exact remainder

$$
 E-C(n)=q^{-n}E .
$$

Here E and the subtraction live in TreeR. This is a full tail identity even for zero amplitudes. Identifying its ratio requires E nonzero. The same coefficient multiplies the first-cylinder signed current, with the sign convention of the limiting Dirichlet-to-Neumann operator. CriticalExterior.same_weight and energy_forces_trace perform the comparison. The profile already uses the equal subdivision of G254 and G255 through G263. The tail identity verifies that profile, and cannot by itself justify its selection. The independent single-terminal experiment in CriticalFree avoids that circular argument.

### 2. Critical Haar boundary and the two limits

CriticalBoundary uses q=b+1. On the fixed alphabet set

$$
 D_r(u,v)=\mathbf1_{u=v}r^{|u|}.
$$

Tracing over matching added letters multiplies every entry by qr. Compatibility on all pairs, including the empty pair, is equivalent to r=1/q. This is uniqueness within that diagonal one-parameter family. Arbitrary projective states need not have this form. At q greater than one the CL188 partition at criticality is bN and has no finite upper bound. For a fixed cylinder depth d, a cutoff of d+t levels gives a normalized mass

$$
 q^{-d}\frac{t}{d+t}
$$

when the denominator is positive. CriticalBoundary.limit proves a positive-tolerance version with a nonnegative deficit and an explicit archimedean threshold. The prefix contribution uses the shorter partition after removing the prefix. The termwise counting convention was checked separately.

CriticalAbel treats a different route. For nonnegative r below 1/q the CL188 normalized prefix mass with t suffix levels has an exact missing tail r^d(qr)^t, uniformly small in d at fixed r. The remaining distance to q raised to −d is between zero and d(1/q−r). Thus fixed words agree on both routes. The tail threshold can depend on r. A simultaneous limit for arbitrary paths is not asserted. The native statements concern rational radial parameters, finite moments and explicit error bounds. The complex operator Gibbs functional and the real beta parametrization in the separate HaarGibbs comparison files are not imported.

G711 and condition_on_alphabet give the exact correction from a larger alphabet of size q to an old alphabet of size m. At depth d the retained mass is (m/q)^d. Its product with the old per-word weight equals the new per-word weight. Raw restriction fails already after one letter when the sizes differ. All arities can occur as contexts. A normalized uniform law on all primitive labels does not follow.

### 3. Competition with the full exterior

CriticalHistory uses the actual binary W0 and rebased child W1 of CL221. Any root edge unit with a label outside the binary parent selection is fixed by both turns. CL229 gives the two fixed-point facts after rebasing. Every common fixed r has zero contrast for the triple-turn comparison. For every completed background X and every finite word w, including words with switches,

$$
 W_w(X+r)=W_w X+r,\qquad
 \operatorname{valid}(X+r,0,w)\iff\operatorname{valid}(X,0,w).
$$

For two distinct omitted labels the same fixed read returns its background value plus one or just its background value. The choice history cannot reconstruct these degrees of freedom. This also supplies a sharp limitation on any claim of universal equilibration of all such reads. It leaves local equilibration on the coupled subspace open. The history test uses strict comparisons, so it need not supply a next move at a tie. No schedule existence follows from equality of admissible histories.

The fixed component and the feeding exterior must be separated. GF_FEEDBACK.md records the mixed term in the active channel. TailLedger and HiddenFeed exhibit later back-action, and EntranceTest.entrance_iff describes when new records spoil unique localization. CriticalShift.convected and survives show that the old two-slot intensity ratio, or a violation thereof, moves unchanged for arbitrary input under the protected register rounds. Fresh entries can coexist with it. These rounds and the two joined turns are different protocols.

### 4. Number, radiation and the two times

CriticalClock evaluates the existing Paper G number clock on the actual lateral modes using its Hilbert pairing. Its eigenvalue n multiplies the CL188 shell weight b(qr)^n. Matching the two indices is a comparison, without a dynamical identification of the carriers. With a=qr, M the sum of n a^n and Z the sum of a^n over the first N levels, the exact identity is

$$
 (1-a)M+N a^N=aZ .
$$

At criticality twice the moment plus N equals N squared. Thus for N positive the mean level is (N−1)/2, unbounded. Interpreting the critical word factor as the ratio of a single thermal oscillator would confuse the factor per word with the factor per shell. No temperature, exponential law, energy quantum or physical occupation assignment was supplied to Lean.

CriticalReception derives the calibrated coefficient algebraically from the existing dyadic preparation. The full two-channel intensity ratio of the two neighboring occupied slots is

$$
 c^4=2^{-2}+2^{-4}+2^{-8}=81/256<1/2.
$$

These are register slots, not consecutive radial shells. The pair of intensities at the moving address is independent of preparation index k and age n. At equal address a common function of that pair can reproduce the signed readings for two marked preparations only if their phase indices agree. The earlier TwoInternalTimes proof requires signed information. These results do not infer a polarization population, particle species, or physical energy from power.

CriticalShift.anchored_lags uses two actual marked worlds, allowing distinct preparation indices. Given a common supplied boost and tick scale, the two null lags are u and v times the elapsed register time with uv=1. If independent rates reproduce the same cycle count over a nonzero elapsed time, two_rates forces the inverse factors and preserves the product. The common-count conditions remain inputs. They require a phase or cycle experiment. A ratio preserved under common scaling cannot calibrate an absolute frequency or temperature.

### 5. Observer cuts and the cosmological question

CriticalPast constructs one coherent past for arbitrary prescribed sequences of anchor pairs, by reversing each actual G564 step. For each present completed vector and these sequences the entire prehistory indexed by lookback depth is unique, energy preserving, pairing preserving and covariant under G568 change of base. This does not impose an admissible strict history backwards or make a protected register write invertible.

For any one finite-energy completed vector and any positive floor, all sufficiently deep side anchors have projected energy below that floor. This uses the native uniform sector tail modulus. It applies at every fixed lookback index. Its threshold may depend on the vector and the index. It does not bound a renormalized density, all possible observer measurements, or regions that follow a moving excitation.

The discrete response, the stabilized observer read and the continuum comparison have different quantifiers. The earlier TwoReductions and UniformFoil results control finite observations of a fixed world. The word boundary describes a separate limit. Neither identifies a spacetime continuum or proves that a discrete origin sits at every continuum point. A reversible discrete past does not decide geodesic completeness. No model of the microwave sky has been fitted.

## Independent review and next tests

1. Check the single-pin sensitivity against G18, including the infinite free exterior. Compare it with the same perturbation in a loaded exterior, keeping the terminal change and the rest of the world fixed. Test whether a nonzero contrast survives the complete cycle.
2. On the subspace actually reached by the competing turns, remove only the proven common fixed component. Test the conditional child covariance after a schedule generated by the full state. A persistent asymmetric moment there would reject even local selection in the tested family.
3. Derive a common state for overlapping observers or exhibit a failed overlap equality after conditional reweighting. Treat depth, chosen arity and horizon independently. Keep the two times separate and measure a signed phase count and an independently financed energy change on the same trajectory.
4. A cosmological hypothesis needs transport between distinct observers, a predicted frequency spectrum, angular and polarization correlations and redshift dependence. A response bound or a free boost cannot provide those observables on its own.

## Verification and reproducibility

Ten additional isolated Lean modules contain 63 theorems and 18 definitions. The project search covered the tracked Lean paths at the baseline, with targeted reading of definitions, proofs and comparison code. The source pins are selected dependencies, not a certificate for every transitive import.

The isolated Lake project rebuilt 25 earlier local research modules and the ten new modules against the native dependency cache. A direct kernel reduction of a large rational comparison was killed by signal 9 during exploration. The final proof uses dyadic identities. An initial axiom probe exposed Classical.choice in a case split and its corollary. The final split uses decEqK. The affected dependencies were rebuilt. Serial kernel replay passed for each new module, and the final probe of all 81 public declarations found only propext and Quot.sound. These checks do not constitute a clean production rebuild or independent review.

For reproduction provide the pinned native dependency objects, including the Phase III modules and the rootless global interfaces, on the isolated Lake search path. Copy the candidate sources listed in support/critical-lakefile.toml.txt to that project and use the file as lakefile.toml. Build each target in order and run the default lake build. Run lake env leanchecker --verbose separately for each new Critical module. Run the contents of support/CriticalProbe.lean.txt as Probe.lean with lake env lean -DwarningAsError=true. See critical-build.log and critical-axioms.log. The independent Python fraction controls exercised 36,949 arithmetic assertions. These checks concern the stated identities and do not simulate the whole Hilbert dynamics.

This is an open research checkpoint. The proof obligation for physical transverse radiation stays open.
