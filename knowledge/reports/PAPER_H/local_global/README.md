# Paper H · Which regional evolutions come from one Ω dynamics?

**Research supplement, 19 December 2026.** [Paper H](../README.md) · [Construction order](../order/README.md) · [Source baseline](https://github.com/antaris82/CNNA-Research/tree/75d6f8fd43a48dee6d7eae4b00db7198846c9764) · [Joint verification](joint/README.md)

A region can fail to predict its next reading even when the global step is reversible and completely specified. On the finite child star the exact answer can change with the sampling interval. The results below distinguish the existence of an underlying map, closure of a particular observation, and selection of a physical time. The 16 Lean drafts are unsealed. The analytical and physical discussion is separate from the formal endpoints.

## 1. One test, three distinct questions

Let $H$ be the named real Ω energy completion at a fixed pin, $P_a$ energy re-minimization at anchor $a$, and $U$ a proposed global step. We call a regional observation $R$ closed at stride $r$ if $RU^r=L_r R$ for every input in $H$. Necessarily, two states with identical observations must still agree after the stride. For a projection this condition suffices by taking $L_r(y)=RU^r y$. In contrast, computing $RU^rR$ supplies an initial representative and says nothing by itself about the omitted part of the state.

| What is specified | Exact test or consequence | Hypothesis that matters |
|---|---|---|
| Full output vectors on embedded inputs | [One nonexpansive extension](COMPLETION.md) iff all pairwise distances are nonincreasing, including between views | Explicit coverage of all finite rational gradient packets and names for outputs |
| One update per projected read | [Unique global map](PROJECTIVE.md) iff $P_a S_d(P_d x)=S_a(P_a x)$ whenever $a\le d$ | A cofinal track of named outputs with an energy Cauchy modulus is supplied for sufficiency |
| Pairing-preserving laws on every projected image | [Only a common sign](RIGIDITY.md) on the real carrier. A family admitting a half step for every step reduces to identity | Every anchor and every preparation, with pairings preserved separately in each view |
| Fixed adjacent R249 word | [No positive stride](EXACT.md) closes the current parent read, [even with total energy](EQUAL.md) | The same nonzero initial read and the same two unit preparations work for all strides |
| All admitted children in one finite star | [Exact classification](SAMPLING.md). The parent read closes precisely for arities $(2,3)$ or $(3,9)$ and a positive multiple of three turns | Each turn consists of two ordered reflections. The word and both arities are fixed |
| Dual detector with all mark ages | [Any finite history can be insufficient](LOGIC.md) even at unit energy | Increase the observation horizon on the same carrier |

The first two rows solve different extension problems. Prescribing a full output and prescribing its projection are different data. A global isometry need not conserve each regional pairing. The common-sign restriction does not exclude energy exchanged with an exterior, transport between regions or memory in the read.

## 2. What the hidden component does

For one fixed reflection pair $W=R_P R_Q$ write $Y_j=PW^j x$. The closed rule

$$Y_{j+2}=2PW Y_{j+1}-Y_j$$

holds on the full carrier. It uses two consecutive vector readings. The same recurrence holds for the admitted child star. For a single adjacent pair take a visible unit mode $v$ and prepare $x=R_Qv$ and $y=R_P R_Qv$. Their common visible part is $(2\lambda-1)v$, and their invisible parts have opposite signs. The next **energy** in the visible region differs at every positive integer sampling distance. There is no claim of a uniform separation at finite precision. The recurrence concerns an unperturbed orbit. A measurement instrument could change that orbit.

For the star use parent projection $D$ at arity $q$ and $E$ the sum of its $q$ admitted child projections at arity $m>q$. All other children remain present in Ω. The image $DE(\ker D)$ is exactly the visible contrast space. Every such contrast can therefore be produced at the parent from an initially invisible contribution. In the two exceptional arity pairs the entire invisible contribution drops out of the parent prediction every third turn. In between, it can matter again. This is a concrete mechanism for unresolved intermediate changes. It entails neither absent intervals of global time nor a preferred sampling rule.

## 3. Where the logical assumptions enter

A finite word can decide membership in its current view. An unbounded search for a future mark is a different task. For the specific family of delayed detector preparations, deciding silence versus its negation for every input stream is equivalent to WLPO. Extracting a hit from negated silence is equivalent to Markov's principle. A witnessed hit or perpetual silence is equivalent to LPO. Strong convergence of all the associated compatible preparations also has exactly this last strength. These are reductions, not added axioms. The unrestricted common-readout question without the tail estimate is separate.

With named representatives and a supplied modulus the diagonal construction works without any of these search principles. It would be incorrect to attach a single automatic change of logic to crossing from a finite word to a completion. Equally, a completed energy vector need not preserve every discrete predicate. See [the compensation current and full cone](LIMITS.md).

## 4. How far this reaches towards time and measurement

* **Discrete construction.** The word order, the choice of which couplings run, the size of the visible alphabet and the count of turns are separate inputs. At $q=2p$ old and newly admitted children even have equal squared overlaps with the incoming read while their next projected couplings differ. A single overlap score cannot predict this difference.
* **From the response boundary to a semiclassical regime.** One can compare two clocks on a chosen compound word. Its coordinate spectrum is conditional on the [joint identification](LIMITS.md). A physical derivation still needs the actual preparations and read maps, an execution law and quantitative control of their evolution under refinement. Time development of the approximating state and variation of the operator with the view must be tested separately.
* **From that regime to a classical continuum.** A common continuous clock requires consistently composed maps and a topology of convergence. Even then, a covariant spacetime action, a positive translation spectrum and a classical observation limit are distinct requirements. A deterministic prediction at selected times cannot supply these by itself.

For a proposed synchronization of nested observations, compare them on the **same** preparation at matching elapsed tick counts using `common_tick`. For a proposed detector record, exhibit which invisible contributions can return, and test whether later returns can overwrite or compete with the entry. These results establish neither a unique event nor a frequency law. They do not prove metastability or a dynamical necessity for infinite repetition.

## 5. Adoption and remaining work

| Open task | Source notes in dependency order |
|---|---|
| CL-215 | [Projected laws, schedule independence and common ticks](PROJECTIVE.md) |
| CL-216 | [Complete outputs, finite gradients and stability](COMPLETION.md) |
| CL-217 | [Rigidity](RIGIDITY.md) · [grid](GRID.md) · [all strides](STRIDE.md) · [arithmetic](EXACT.md) · [equal energy](EQUAL.md) |
| CL-218 | [Two native overlaps](OVERLAP.md) · [coordinate spectrum](SPECTRUM.md) · [limits and open identification](LIMITS.md) |
| CL-219 | [Admitted star](STAR.md) · [crossing span](SPAN.md) · [stride obstruction](STARSTRIDE.md) · [resonance](RESONANCE.md) · [classification](SAMPLING.md) |
| CL-220 | [Detector histories, tightness and logical strength](LOGIC.md) |

Use the [source manifest](joint/sources.tsv) for the actual import order across tasks. The six records are separate from CL-209 and CL-213. The [CL-213 successor support candidate](../../../../candidates/CR-dot-9ff1d87b698045a3964ee1f93d53bbbc/8f6fe66af1604af2aaf470f234e41ce8/REPORT.md) tests transport between successive charts under an alphabet bound. The present stride tests keep their word fixed. They do not reserve, verify, integrate or release any candidate. The earlier counts in Paper H and the order supplement are historical snapshots.
