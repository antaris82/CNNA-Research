# Sixteen submissions from integrated native endpoints

[Series guide](../PAPER_INTERFACES.md) · [Review index](README.md) · [All 706 integrated anchors](INTEGRATED_ANCHORS.tsv)

Review the stated hypotheses, the exact Lean statement and the scope together. These source-level proposals use existing integration evidence. Each selected declaration was checked for file SHA-256, source span, name, module and type and value hashes in the receipt’s scoped export. This check did not rerun Lean for the production modules. The 66 selected theorems had no P link at the baseline. The other 640 entries include support definitions and separate results. They receive no approval through this selection.

The revision and text below are a reading copy of the submissions. Use the canonical database for current decisions. An integration may include several modules. Each source link points to the beginning of the checked declaration range, which may include the docstring.

| Profile | Change | Paper | Selected / inventory | Subject |
|---|---|---|---:|---|
| [P139](#p139) | [CL-99](../../../knowledge/integrations/c59a2cd65b5d440fb95c18953e456875.json) | D1 | 4/35 | Collective sibling residual and the obstruction to one-coordinate support |
| [P140](#p140) | [CL-100](../../../knowledge/integrations/bd0a529ccd3a4c3f9dbb5148a46e0129.json) | E | 2/24 | Finite powers of the scaled sibling compression and a persistent contrast |
| [P141](#p141) | [CL-101](../../../knowledge/integrations/cf81ec8d4870433daded99fcc3405b85.json) | B | 5/25 | Logical strength and finite certification of a first-hit diagonal gap |
| [P142](#p142) | [CL-102](../../../knowledge/integrations/504245a3009847319eb431f2a951d278.json) | D1 | 6/31 | Removing one balanced R249 read with exact orthogonal energy accounting |
| [P143](#p143) | [CL-103](../../../knowledge/integrations/f9f551556c074550971b4c2fa14e514d.json) | D1 | 5/28 | Sibling-frame resolution, omitted-cut deficit and nonnegative energy weights |
| [P144](#p144) | [CL-104](../../../knowledge/integrations/2eb3307c1aff44d09e56ac830512d75d.json) | D2 | 4/130 | Prepared outlet orbit, emitted tail and a returning input |
| [P145](#p145) | [CL-105](../../../knowledge/integrations/e857e0ff1e844777a4b49880232c1709.json) | E | 4/57 | Full sibling weights cannot have positive singleton support |
| [P146](#p146) | [CL-106](../../../knowledge/integrations/7664d8ce0410446488033018bc2bb342.json) | C | 3/31 | Common adjacent rotation preserves relative phase coordinates |
| [P147](#p147) | [CL-107](../../../knowledge/integrations/107026bc2db34afa9a0fa4fce3b7dd2f.json) | D2 | 4/27 | Sibling word action and scaled finite cross window |
| [P148](#p148) | [CL-108](../../../knowledge/integrations/6e701c550a784e10a7b823d161043caa.json) | E | 4/19 | Sibling Gram obstruction and the two-sign coordinate contrast |
| [P149](#p149) | [CL-109](../../../knowledge/integrations/fb38b75102774816984d44a31b4065e0.json) | E | 3/79 | Finite axis-fed protected records have two nonzero energies |
| [P150](#p150) | [CL-110](../../../knowledge/integrations/ab445d920dc1466bb9d17ca7894db0e4.json) | D1 | 5/41 | Green pairing by cut flux and exact register dipole cost |
| [P151](#p151) | [CL-111](../../../knowledge/integrations/52100372bbb649c6bccd4c4cf930be5e.json) | E | 4/28 | Pulled record contrast, opposite pairings and scaling obstruction |
| [P152](#p152) | [CL-112](../../../knowledge/integrations/309f06209b0b496791b4d615b33cea0a.json) | D2 | 5/32 | Finite hull cut multipliers, composition and diagonal sum |
| [P153](#p153) | [CL-113](../../../knowledge/integrations/544f92715d2d47be9fdd55112f6c1260.json) | D1 | 3/94 | Single-edge Green update and the weighted four-point condition |
| [P154](#p154) | [CL-114](../../../knowledge/integrations/a18298a5bf18427caeb99a2e156738ee.json) | D2 | 5/25 | Two-mode Ritz tangent and strict rate drop for a supplied normalized filter |

## P139

**D1 · Collective sibling residual and the obstruction to one-coordinate support**

Let P=k+2, L a duplicate-free child list, C_L the native sibling chart and f a QStar coefficient function. Write S_L for P² times base reminimization of the sum of the listed sibling-cut projections. On the named Haar completion the residual P(I−S_L)C_L(f) equals (Σ_L f) C_L(1). For a nonempty proper list it vanishes exactly when Σ_L f=0. If |L|<P and the sum is nonzero, the residual cannot equal C_L(a δ_j) for any rational a whenever L contains a child distinct from j. For a full duplicate-free enumeration in any order the residual always vanishes.

CL-99. The coefficients are native rationals on the specified chart. The distinct-child premise matters for singleton lists. The proper-list kernel criterion does not extend to the full enumeration. This is a support obstruction for the specified residual, with no assertion about exclusive detector events.

[CL-99 receipt](../../../knowledge/integrations/c59a2cd65b5d440fb95c18953e456875.json) · [Scoped export](../../../knowledge/integrations/c59a2cd65b5d440fb95c18953e456875/environment_added.tsv) · revision `ac55ecd475f80d0c9f65f2744ce6bfbabf52879dbf1a1a5ad61b899b00be9735`

- [`LocalStar.Rootless.c99_carrier_residual`](../../../PHASE_III/Phase3_0212/C99Carrier.lean#L69)
- [`LocalStar.Rootless.c99_proper_carrier_kernel`](../../../PHASE_III/Phase3_0212/C99Carrier.lean#L166)
- [`LocalStar.Rootless.c99_no_singleton_carrier`](../../../PHASE_III/Phase3_0212/C99Carrier.lean#L181)
- [`LocalStar.Rootless.c99_carrier_full_any_order`](../../../PHASE_III/Phase3_0212/C99Carrier.lean#L233)

## P140

**E · Finite powers of the scaled sibling compression and a persistent contrast**

On the native sibling chart C_L with P=k+2 children and duplicate-free L of nonzero count r, let m=(Σ_L f)/r for QStar coefficients f. For every unary count n the nth iterate of the scaled step S_L (P² times base reminimization of the sum of the listed sibling-cut projections) on C_L(f) equals C_L(j ↦ f(j)−m+(1−r/P)^n m). If r<P and L contains two distinct children, some zero-sum f gives a nonzero chart vector fixed by every iterate.

CL-100. These are repeated applications of c100ActualStep at a fixed node, arity and list. The persistent witness is existential on a proper list. No assertion about a single final observation of uncompressed evolution, a continuous-time limit or record selection.

[CL-100 receipt](../../../knowledge/integrations/bd0a529ccd3a4c3f9dbb5148a46e0129.json) · [Scoped export](../../../knowledge/integrations/bd0a529ccd3a4c3f9dbb5148a46e0129/environment_added.tsv) · revision `f1a5960206fca8e4f7e5c1580153404d8f569bdf5624a285d19bd291f81afbac`

- [`LocalStar.Rootless.c100_actual_powers`](../../../PHASE_III/Phase3_0213/CL100Powers.lean#L127)
- [`LocalStar.Rootless.c100_persistent_actual_contrast`](../../../PHASE_III/Phase3_0213/CL100Selection.lean#L103)

## P141

**B · Logical strength and finite certification of a first-hit diagonal gap**

For a Boolean stream p on TreeN let x=TreeR.markovReal QStar p. For diag(1,1−x) on pairs of TreeR QStar, tie means the second basis vector retains second coordinate 1, and the gap is 1 minus that coordinate. The gap equals x. The universal tie-or-positive-gap disjunction is equivalent to TreeR.LPO. The universal tie-or-negated-tie disjunction is equivalent to TreeR.WLPO. No Boolean read of the rational approximant stream agreeing with its all-zero answer on all prefixes zero through a fixed n can decide positive gap on this entire family. For each supplied rational d>0 there exists a horizon n uniform over streams with gap at least d. The bounded first-hit search then finds j≤n with p(j)=true and gap exactly the embedded dyadic ε_j.

CL-101. The logical equivalences are propositional. The prefix obstruction uses the named markovSeq representation and a fixed horizon. The finite certificate requires a supplied positive gap bound. No unrestricted spectral-rank algorithm or identification with a general response operator is claimed.

[CL-101 receipt](../../../knowledge/integrations/cf81ec8d4870433daded99fcc3405b85.json) · [Scoped export](../../../knowledge/integrations/cf81ec8d4870433daded99fcc3405b85/environment_added.tsv) · revision `997e751873013ebf7d8f6cf847da876aa173dbc2dfdcbdf5a30b24a0d354712c`

- [`LocalStar.Rootless.c101_gap_eq`](../../../PHASE_III/Phase3_0212/CL101Spectral.lean#L44)
- [`LocalStar.Rootless.c101_gap_lpo`](../../../PHASE_III/Phase3_0212/CL101Spectral.lean#L120)
- [`LocalStar.Rootless.c101_gap_wlpo`](../../../PHASE_III/Phase3_0212/CL101Spectral.lean#L129)
- [`LocalStar.Rootless.c101_no_finite_prefix_gap`](../../../PHASE_III/Phase3_0212/CL101Spectral.lean#L182)
- [`LocalStar.Rootless.c101_cert_bound`](../../../PHASE_III/Phase3_0212/CL101Spectral.lean#L164)

## P142

**D1 · Removing one balanced R249 read with exact orthogonal energy accounting**

Let A: TreeN → QStar be balanced on the P=k+2 child indices, let j be a child and put D=A−A_j r249Amplitude(k,j). Then D is balanced and D_j=0. Among decompositions A_i=D'_i+a r249Amplitude(k,j)_i on the child indices with D'_j=0, one has a=A_j and D'_i=D_i on those indices. At the empty word, the R249 block for D pairs to zero with r249Eval at j. The energy of the block for A is the energy of the block for D plus the embedded square A_j².

CL-102. Uniqueness concerns values on the child indices, with no conclusion about unused TreeN coordinates. The orthogonality and energy identity use the actual empty-word blocks at a common node and arity. This is a static decomposition, with no assumption that a dynamical step implements the removal.

[CL-102 receipt](../../../knowledge/integrations/504245a3009847319eb431f2a951d278.json) · [Scoped export](../../../knowledge/integrations/504245a3009847319eb431f2a951d278/environment_added.tsv) · revision `ecaba76b33c1c27b4781315882ea9fce90676947317119ae7a72b2fd7f3b34f3`

- [`C102.remove_zero`](../../../PHASE_III/Phase3_0212/C102Split.lean#L20)
- [`C102.remove_balanced`](../../../PHASE_III/Phase3_0212/C102Split.lean#L25)
- [`C102.remove_split`](../../../PHASE_III/Phase3_0212/C102Split.lean#L31)
- [`C102.remove_unique`](../../../PHASE_III/Phase3_0212/C102Split.lean#L37)
- [`C102.actual_orthogonal`](../../../PHASE_III/Phase3_0212/C102Split.lean#L88)
- [`C102.actual_energy_split`](../../../PHASE_III/Phase3_0212/C102Split.lean#L115)

## P143

**D1 · Sibling-frame resolution, omitted-cut deficit and nonnegative energy weights**

Let P=k+2, v_i=ffMCSibV at one node and arity, and x the full enumerated sibling chart with QStar coefficients. For a list L the scaled cuts S_L x (P² times base reminimization of the sum of the listed sibling-cut projections) equal the sum of ((P−1)/P)⟨x,v_i⟩v_i over L. The full enumeration resolves x. If L followed by K lists every child exactly once, x−S_L x equals the effect sum over K. The weights ((P−1)/P)⟨x,v_i⟩² are nonnegative and their full sum is the energy of x.

CL-103. The resolution and energy sum are restricted to the specified rational sibling chart. The partition identity needs both coverage and absence of repetitions. The weights use the frame factor. Orthogonal detector slots, a selected child and a probability law do not follow from these identities.

[CL-103 receipt](../../../knowledge/integrations/f9f551556c074550971b4c2fa14e514d.json) · [Scoped export](../../../knowledge/integrations/f9f551556c074550971b4c2fa14e514d/environment_added.tsv) · revision `21c6fb83aad478c948999f7fccc2870ad3cef2cdbc324b44e58306e6b68d181e`

- [`LocalStar.Rootless.c103_actual_cut_effects`](../../../PHASE_III/Phase3_0212/C103Frame.lean#L138)
- [`LocalStar.Rootless.c103_full_resolution`](../../../PHASE_III/Phase3_0212/C103Frame.lean#L52)
- [`LocalStar.Rootless.c103_deficit`](../../../PHASE_III/Phase3_0212/C103Frame.lean#L152)
- [`LocalStar.Rootless.c103_weight_nonneg`](../../../PHASE_III/Phase3_0212/C103Ledger.lean#L16)
- [`LocalStar.Rootless.c103_weight_sum`](../../../PHASE_III/Phase3_0212/C103Ledger.lean#L26)

## P144

**D2 · Prepared outlet orbit, emitted tail and a returning input**

Fix a native pin p, lateral site g and child k whose index differs from both outlet and inlet indices. Put U=cl104U p g k and a=cl104A b. For every b and finite n the outlet orbit from U is aⁿU plus cl104Tail p g k b n. The buffer read retains precisely aⁿU. The tail has self-pairing 1−(aⁿ)². The age-zero lateral output has zero initial buffer read and a nonzero read −cl104Beta(b) U after one step.

CL-104. The attenuation formula uses the specified preparation. It does not imply autonomous decay for arbitrary inputs, a probabilistic event law or a continuum limit.

[CL-104 receipt](../../../knowledge/integrations/2eb3307c1aff44d09e56ac830512d75d.json) · [Scoped export](../../../knowledge/integrations/2eb3307c1aff44d09e56ac830512d75d/environment_added.tsv) · revision `9a9310a445a6b29f13bc9b2e9cb99c746a4c92786029baa398507735086e1543`

- [`LocalStar.Rootless.cl104_orbit_u`](../../../PHASE_III/Phase3_0212/CL104Outlet.lean#L391)
- [`LocalStar.Rootless.cl104_cut_orbit_u`](../../../PHASE_III/Phase3_0212/CL104Outlet.lean#L458)
- [`LocalStar.Rootless.cl104_tail_energy`](../../../PHASE_III/Phase3_0212/CL104Outlet.lean#L473)
- [`LocalStar.Rootless.cl104_incoming_counterexample`](../../../PHASE_III/Phase3_0212/CL104Outlet.lean#L520)

## P145

**E · Full sibling weights cannot have positive singleton support**

For any x in the named Haar completion at o and native index k use the full enumeration of children of r248Arity k. The signed sibling pairings sum to zero. Write wᵢ=c103Weight o k x i. Vanishing outside j forces wⱼ=0. All distinct products wᵢwⱼ vanish exactly when all wᵢ vanish. This is impossible if the sum of the weights has a strictly positive rational lower bound.

CL-105. Full family with the specified pairing and weights. Neither a proper sublist nor a different detector read is covered.

In particular, under the positive budget hypothesis the distinct products cannot all vanish. The equivalence itself still holds.

[CL-105 receipt](../../../knowledge/integrations/e857e0ff1e844777a4b49880232c1709.json) · [Scoped export](../../../knowledge/integrations/e857e0ff1e844777a4b49880232c1709/environment_added.tsv) · revision `3a97320fbc143c54d0cc21ca88f6d69074f7bdb527c6ff35af6717b436375912`

- [`LocalStar.Rootless.c105_signed_pairing_sum_zero`](../../../PHASE_III/Phase3_0212/C105Obstruction.lean#L14)
- [`LocalStar.Rootless.c105_no_actual_singleton`](../../../PHASE_III/Phase3_0212/C105Obstruction.lean#L39)
- [`LocalStar.Rootless.c105_actual_pairwise_zero_iff`](../../../PHASE_III/Phase3_0212/C105Obstruction.lean#L51)
- [`LocalStar.Rootless.c105_actual_positive_budget_obstruction`](../../../PHASE_III/Phase3_0212/C105Obstruction.lean#L64)

## P146

**C · Common adjacent rotation preserves relative phase coordinates**

Fix p,b and any children c,e of the indicated arity. At a common finite tick n the actual chart read from z is the coordinate product of (ffFoilAdjacentCoord b)ⁿ and z. The cross coordinate z times the conjugate of w is invariant when the two reads use c and e respectively at the same b,n. Its squared coordinate norm factors as the product of those of z and w.

CL-106. Native rotation coordinates. The two chart evaluations do not establish joint observation, a common preparation of two records, or invariance for unequal clocks.

[CL-106 receipt](../../../knowledge/integrations/7664d8ce0410446488033018bc2bb342.json) · [Scoped export](../../../knowledge/integrations/7664d8ce0410446488033018bc2bb342/environment_added.tsv) · revision `2081fb94a0bcee86dc575b8f1ebbdbb876994b79016788f8a90cf36d80b844fa`

- [`LocalStar.Rootless.c106_actual_read`](../../../PHASE_III/Phase3_0212/CL106Phase.lean#L53)
- [`LocalStar.Rootless.c106_actual_common`](../../../PHASE_III/Phase3_0212/CL106Phase.lean#L65)
- [`LocalStar.Rootless.c106_cross_norm`](../../../PHASE_III/Phase3_0212/CL106Phase.lean#L17)

## P147

**D2 · Sibling word action and scaled finite cross window**

Fix p,k and a duplicate-free child list L. Use the specified sibling chart vector with QStar weights f summing to zero on L in true mode and constant ones otherwise. Form its native sum residual over the base cut. For λ=c107SiblingLambda k L mode supply h with h²=λ−λ². The listed cuts followed by the base act on this chart for n steps by powers of the unit coordinate c107WordCoord e λ h, with e the list-word parity. A shared factor e with e²=1 cancels in the cross of two such coordinates. Separately, for coordinates u,v,z,w and real scale d, the finite scaled cross window M=d Σ_{j<n} cross(uʲz,vʲw) equals G cross(z,w), where G=c107Factor(cross(u,v),n,d). For squared coordinate norm D one has D(z)D(w)−D(M)=D(z)D(w)(1−D(G)).

CL-107. The square-root witness is supplied. The chart may be degenerate. The finite window allows arbitrary scale and gives no normalization, faithful clock read or infinite-time assertion.

For the sibling vector v and the sum residual x the chart is h z₁ v + z₂ x. Its action alone supplies no injectivity.

[CL-107 receipt](../../../knowledge/integrations/107026bc2db34afa9a0fa4fce3b7dd2f.json) · [Scoped export](../../../knowledge/integrations/107026bc2db34afa9a0fa4fce3b7dd2f/environment_added.tsv) · revision `b0025e7d4a1cdd05da45c705239eb18ae9de437ee592b5485e0feec20446383c`

- [`LocalStar.Rootless.c107_actual_word`](../../../PHASE_III/Phase3_0212/CL107Actual.lean#L93)
- [`LocalStar.Rootless.c107_parity_cancels`](../../../PHASE_III/Phase3_0212/CL107Actual.lean#L112)
- [`LocalStar.Rootless.c107_window_factor`](../../../PHASE_III/Phase3_0212/CL107Window.lean#L95)
- [`LocalStar.Rootless.c107_window_determinant`](../../../PHASE_III/Phase3_0212/CL107Window.lean#L108)

## P148

**E · Sibling Gram obstruction and the two-sign coordinate contrast**

At a fixed node and k write Vᵢ=ffMCSibV p k i. The native pairing has diagonal 1 and for distinct children off-diagonal −1/r249M(k), which is nonzero. Separately, for coordinate vectors u,v and real coefficients a,b, the squared norms of the plus and minus c108Read outputs differ by 4ab times the first component of c106Cross u v.

CL-108. The contrast is a coordinate identity. It supplies no isometric identification of distinct sibling vectors with orthogonal detector channels.

[CL-108 receipt](../../../knowledge/integrations/6e701c550a784e10a7b823d161043caa.json) · [Scoped export](../../../knowledge/integrations/6e701c550a784e10a7b823d161043caa/environment_added.tsv) · revision `2f91158a8e41bc984ce8417414030e26c20d7cafc9048d7c099df0d4155ca6e0`

- [`LocalStar.Rootless.c108_actual_gram_diag`](../../../PHASE_III/Phase3_0212/CL108.lean#L24)
- [`LocalStar.Rootless.c108_actual_gram_off`](../../../PHASE_III/Phase3_0212/CL108.lean#L30)
- [`LocalStar.Rootless.c108_actual_not_orthogonal`](../../../PHASE_III/Phase3_0212/CL108.lean#L36)
- [`LocalStar.Rootless.c108_read_contrast`](../../../PHASE_III/Phase3_0212/CL108.lean#L96)

## P149

**E · Finite axis-fed protected records have two nonzero energies**

For g.arity=TreeN.zero, native indices b,f,m and child c at r248Arity b, the two register energies of c109State g b f m c x y are (x+y)²/2 and (x−y)²/2 respectively. After n actual adjacent response ticks from the axis chart (1,0) the chart coordinates are z=(ffFoilAdjacentCoord b)ⁿ. Their squared difference z₁²−z₂² is apart from zero. Feeding this z gives strictly positive energy product and both register energies apart from zero for all finite n and m.

CL-109. Binary site, axis preparation and the specific protected feeder. This excludes exact finite exclusivity there. Other inputs, asymptotic margins and physical detector clicks are outside the claim.

Here the defect means the difference of the squares, z₁²−z₂².

[CL-109 receipt](../../../knowledge/integrations/fb38b75102774816984d44a31b4065e0.json) · [Scoped export](../../../knowledge/integrations/fb38b75102774816984d44a31b4065e0/environment_added.tsv) · revision `157865a174ae16b2097873e22523f779674f1299c28559d8ca3d4db8994916d6`

- [`LocalStar.Rootless.c109_feeder_register_energies`](../../../PHASE_III/Phase3_0212/C109Feeder.lean#L187)
- [`LocalStar.Rootless.c109_mirror_defect_apart`](../../../PHASE_III/Phase3_0212/C109Trace.lean#L158)
- [`LocalStar.Rootless.c109_axis_fed_records_both_lit`](../../../PHASE_III/Phase3_0212/C109Trace.lean#L183)

## P150

**D1 · Green pairing by cut flux and exact register dipole cost**

On OmegaNode TreeN.zero fix a pin a. For finite vertex lists X,Y and QStar coefficient functions q,r, the native Green balanced pairing equals the sum over the computed terminal hull of X ++ Y at a of F(X,q,e) F(Y,r,e), where F sums the listed coefficients whose paths from a traverse e. For the dipole m(G_a(x,·)−G_a(y,·)), the edge drop is nonzero exactly on the computed x–y path when m ≠ 0. For every m its energy on that path is m² times the computed distance. The two gf110Register roots of any FFLateralSite have distance two and hence dipole energy 2m².

CL-110 / GF1. Finite list sums with multiplicities and the actual oriented edges. No assumption that the coefficients arise from a packet, no law selecting m, no identification with a transported record energy or measured charge.

[CL-110 receipt](../../../knowledge/integrations/ab445d920dc1466bb9d17ca7894db0e4.json) · [Scoped export](../../../knowledge/integrations/ab445d920dc1466bb9d17ca7894db0e4/environment_added.tsv) · revision `09a71d73c660f5517f1f8debd2339cac868e4c3d561ba66cb46d7538cb92b641`

- [`LocalStar.Rootless.gf110_pairing_actual_hull`](../../../PHASE_III/Phase3_0212/CL110Flux.lean#L92)
- [`LocalStar.Rootless.gf110_dipole_support`](../../../PHASE_III/Phase3_0212/CL110Dipole.lean#L52)
- [`LocalStar.Rootless.gf110_dipole_energy`](../../../PHASE_III/Phase3_0212/CL110Dipole.lean#L141)
- [`LocalStar.Rootless.gf110_register_distance`](../../../PHASE_III/Phase3_0212/CL110Dipole.lean#L102)
- [`LocalStar.Rootless.gf110_register_dipole_energy`](../../../PHASE_III/Phase3_0212/CL110Dipole.lean#L173)

## P151

**E · Pulled record contrast, opposite pairings and scaling obstruction**

At a zero-axis pin p take an FFLateralSite g of arity zero, a level f with g.arity.PathLE f and x = ffDRPSourceOnly p g f a b. Let l,r be its false and true pulled records at arbitrary respective ages, B the completion pairing, L = B(l,l), R = B(r,r). The foil axis turn on x equals R l − L r. For V = c111Contrast p d l r, defined as d(L−R) times the axis turn on l+r, B(x,V) = 0 and B(l,V) = −B(r,V) = d(L−R)LR. Equal self-pairings give V = 0. For any orthogonal pair, common scaling by t multiplies the turn on the sum by t³ and the contrast by t⁵. When V ≠ 0 and t⁵ ≠ t, the scaled contrast differs from tV.

CL-111 / GF2. Native TreeR QStar scalars, supplied d and the named Haar completion. The first pairings concern the specified source and pulled records. Orthogonality to x is a tangent statement. It supplies neither a finite energy-preserving step nor a rule selecting an outcome.

[CL-111 receipt](../../../knowledge/integrations/52100372bbb649c6bccd4c4cf930be5e.json) · [Scoped export](../../../knowledge/integrations/52100372bbb649c6bccd4c4cf930be5e/environment_added.tsv) · revision `f08e33dcd91f98dcdbb44acd8fbcc0b6477b723313d99e077f611bd7505eb97f`

- [`LocalStar.Rootless.c111_actual_pulled`](../../../PHASE_III/Phase3_0214/CL111Pulled.lean#L88)
- [`LocalStar.Rootless.c111_equal_fixed`](../../../PHASE_III/Phase3_0214/CL111Pulled.lean#L49)
- [`LocalStar.Rootless.c111_scaling`](../../../PHASE_III/Phase3_0214/CL111Pulled.lean#L54)
- [`LocalStar.Rootless.c111_no_fixed_homogeneous_update`](../../../PHASE_III/Phase3_0214/CL111Pulled.lean#L120)

## P152

**D2 · Finite hull cut multipliers, composition and diagonal sum**

Let B be a list of zero-axis Omega vertices with pin a in B. For x,y in B and c in QStar the product over the computed terminal hull of factors 1 on the same side of each cut and c on opposite sides is c raised to the computed distance d(x,y). For an arbitrary QStar entry function u, the corresponding hull multipliers satisfy H_c(H_b(u))(x,y) = H_(cb)(u)(x,y) for every b in QStar and preserve the sum of the diagonal over B. On a single cut the output entry k is c u(x,y) + (1−c) 1_{same side} u(x,y), and 2k = ((1+c)+(1−c) σ_x σ_y) u(x,y), with signs +1 and −1 for the false and true sides.

CL-112 / GF3. Finite entrywise equalities on the specified list. The one-cut identities hold for arbitrary vertices. The parameters need no interval restriction here. No positivity, complete positivity, stochastic interpretation, detector law or infinite extension is asserted.

[CL-112 receipt](../../../knowledge/integrations/309f06209b0b496791b4d615b33cea0a.json) · [Scoped export](../../../knowledge/integrations/309f06209b0b496791b4d615b33cea0a/environment_added.tsv) · revision `a8b53d11ba89e065b5e9f20926c2ecb60436f107c36a2072a2c692467adb7c48`

- [`LocalStar.Rootless.gf112_hull_product`](../../../PHASE_III/Phase3_0212/CL112Hull.lean#L122)
- [`LocalStar.Rootless.gf112_channel_mul`](../../../PHASE_III/Phase3_0212/CL112Channel.lean#L92)
- [`LocalStar.Rootless.gf112_trace_fixed`](../../../PHASE_III/Phase3_0212/CL112Channel.lean#L77)
- [`LocalStar.Rootless.gf112_cut_channel_instrument`](../../../PHASE_III/Phase3_0212/CL112Channel.lean#L53)
- [`LocalStar.Rootless.gf112_cut_channel_signs`](../../../PHASE_III/Phase3_0212/CL112Channel.lean#L59)

## P153

**D1 · Single-edge Green update and the weighted four-point condition**

At a zero-axis Omega pin o, let χ(x) indicate membership of a fixed oriented edge e in the computed o–x path. Giving e weight r in QStar and all other edges weight one changes the unit Green entry G_o(x,y) by (r−1)χ(x)χ(y). The corresponding distance expression is the computed unit distance plus (r−1)(χ(x)−χ(y))². For r > 0 and any four vertices a,b,c,d, the largest of the three opposite-pair sums d_r(a,b)+d_r(c,d), d_r(a,c)+d_r(b,d), d_r(a,d)+d_r(b,c) is attained at least twice.

CL-113 / GF4. One chosen edge with one supplied weight. The update identities are algebraic for arbitrary r. The quartet conclusion here uses strictly positive r. No inference of weights from observations, general perturbation theorem or time evolution.

[CL-113 receipt](../../../knowledge/integrations/544f92715d2d47be9fdd55112f6c1260.json) · [Scoped export](../../../knowledge/integrations/544f92715d2d47be9fdd55112f6c1260/environment_added.tsv) · revision `1cd067dd77879dca46bd9738f6d6125014bbe71aac45770d0e9f130c3f424664`

- [`LocalStar.Rootless.gf113_rank_one`](../../../PHASE_III/Phase3_0215/CL113Update.lean#L33)
- [`LocalStar.Rootless.gf113_distance_update`](../../../PHASE_III/Phase3_0215/CL113Update.lean#L93)
- [`LocalStar.Rootless.gf113_weighted_four_point`](../../../PHASE_III/Phase3_0215/CL113Quartet.lean#L195)

## P154

**D2 · Two-mode Ritz tangent and strict rate drop for a supplied normalized filter**

For each spine pin z, in the c114Chart of the binary low and high modes, write ρ = a²+2b². The native c114Ritz map sends the chart vector x with coordinates (a,b) to the chart vector with coordinates (a−ρa,2b−ρb). If a²+b² = 1 this becomes (−ab²,a²b), with pairing against x zero and self-pairing a²b². The map on the completion fails additivity. If both (a,b) and (ca,crb) have unit squared length, a²,b²,c² are strictly positive and r² < 1, then ρ(ca,crb) < ρ(a,b).

CL-114 / GF5. Native TreeR QStar coefficients on a specified two-mode chart and the named completion. The rate comparison is conditional on a supplied normalized filter. It constructs no normalizer, selects no trajectory and assigns no physical mass or decay law.

[CL-114 receipt](../../../knowledge/integrations/a18298a5bf18427caeb99a2e156738ee.json) · [Scoped export](../../../knowledge/integrations/a18298a5bf18427caeb99a2e156738ee/environment_added.tsv) · revision `4715a21ce49c6e2105d3fbd35480f833e5a8959576d8c92b7f255e303690ff6d`

- [`LocalStar.Rootless.c114_ritz_chart`](../../../PHASE_III/Phase3_0212/CL114Ritz.lean#L71)
- [`LocalStar.Rootless.c114_ritz_unit`](../../../PHASE_III/Phase3_0212/CL114Ritz.lean#L88)
- [`LocalStar.Rootless.c114_unit_tangent_norm`](../../../PHASE_III/Phase3_0212/CL114Ritz.lean#L103)
- [`LocalStar.Rootless.c114_not_additive`](../../../PHASE_III/Phase3_0212/CL114Filter.lean#L74)
- [`LocalStar.Rootless.c114_rate_strict_drop`](../../../PHASE_III/Phase3_0212/CL114Filter.lean#L42)
