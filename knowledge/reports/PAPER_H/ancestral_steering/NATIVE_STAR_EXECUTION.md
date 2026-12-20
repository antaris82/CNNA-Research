# Full directed star execution: a phase-sensitive native return and a fixed-carrier generator obstruction

## Statement and scope

Historical unsealed analytic continuation of proposed CL-293/294/295, existing CL-213, CL-219 and CL-247–252, with E/F measurement interfaces. Author: ChatGPT. Source-only research pin `1deee65ae45295e75eb30acbc8e1e637377a1c0b`; main observed at start `67c571ea3b3019f435dcaad783b354d6bc26092c`. Do not modify the registration target d784717 or invent a new task. This supplement uses the actual sector projection identities of the common real edge Hilbert realization. The exact finite calculations do not require the hypothetical G_eta, fitted scalar w_j, or external controller from earlier comparisons. They are conditional on executing specified words of native projection reflections. They are not a derivation of the execution rule itself, a Lean kernel replay, an autonomous physical clock, or an exclusive event.

Throughout, q>=2 is actual parent arity and q+1 is actual child arity, not the arity index. Rightmost factor acts first. The directed incidence and first q admitted labels are retained, including the inherited order. We test both ascending sweeps and explicitly labelled negative controls; reverse order need not preserve the primitive admission history.

## 1. Reuse: exact reduction of FULL sector projections, not just row compression

Let D=P_(v,q), F_i=P_(v.i,q+1) for i<q and E=sum_i F_i. F_i F_j=0 for distinct siblings by disjoint edge support. Let w_i be the actual unit R249 evaluation contrasts at the root v, with the sign convention of MIX, and let W=span(w_i). Write

    rho=(q-1)/q, mu=1/q², a=rho mu=(q-1)/q³,
    g_ij=<w_i,w_j>=1 for i=j, -1/(q-1) otherwise.

W has dimension q-1; the normalized regular simplex is tight: sum_i |w_i><w_i|=I_W/rho. Use STAR and its actual Lean draft, especially one_column, single_rank, compression, star_pair and star_idem. They give D w_i=w_i, D E w_i=mu w_i, and D F_i w_j=a g_ij w_i, F_i w_j=g_ij F_i w_i. The coefficient a follows also by tight-frame summation of the single column. No rate is fitted. This is the full sector overlap for adjacent arities, not the root-row compressed coefficient in AUTONOMOUS_BIRTH.

Set b=sqrt(a), f_i=F_i w_i/b and d_i=b w_i. Since ||F_i w_i||²=<w_i,D F_i w_i>=a, each f_i is a unit response vector supported in its own child cone. All f_i are orthogonal. Exactly,

    D d_i=d_i,       D f_i=d_i,
    F_i d_j=a g_ij f_i,       F_i f_j=delta_ij f_i,
    <d_i,d_j>=a g_ij,   <d_i,f_j>=a g_ij.

Use the finite space V=W+span(f_i) of dimension 2q-1. It reduces D and each F_i by these identities and self-adjointness. Crucially, the complement is also controlled: CrossingSpanDraft.crossing_child states D F_i (I-D) has image in W. On V-perp the image is in V-perp as well, so it vanishes. By adjoint the other crossing block vanishes, and D and F_i commute on V-perp. Thus any squared two-reflection factor (R_Fi R_D)^2 acts IDENTITY there; the corresponding grouped square with E does too. This proves an exact finite reduction for all words of these squared factors on the WHOLE common Hilbert carrier. It does not assume the rest of the sector projections have finite rank.

For independent Euclidean realization, use the isometric span of the f_i and an orthogonal copy of the q-1-dimensional contrast space. If x is a zero-sum unit vector in R^q then the parent unit w(x) has f-coordinates sqrt(mu)x and residual coordinates sqrt(1-mu)x. This realizes the Gram relations. The control file uses both exact rational Gram coordinates d_i,f_i (which may have the single relation sum d_i=0) and independent Euclidean coordinates; no inverse of a singular Gram matrix is used.

## 2. Individual directed return: exact sign instead of assumed coupling

Let R_A=I-2A (the opposite convention 2A-I gives the same two-letter products). Execute the parent D followed by child F_i twice:

    U_i=(R_Fi R_D)^2.

On the unit plane (w_i, h_i) with h_i=(f_i-b w_i)/sqrt(1-a), the two-letter product is the rotation of angle pi-2 arcsin(b). The squared product is the small rotation of angle -4 arcsin(b), modulo 2pi. Orient this plane as written. Off this plane the squared factor is identity by the crossing result. Therefore the exact operator on the full carrier is

    U_i = I -8 d_i d_i* -8a f_i f_i*
            +4 d_i f_i* -4(1-4a) f_i d_i*.             (1)

Here juxtaposition u v* denotes the rank-one map x↦u<v,x>. This follows by expressing the rotation in the orthonormal plane or multiplying the two reflections. In particular for x=sum_k (u_k d_k+v_k f_k), (1) only changes coefficients u_i and v_i:

    D_i=<d_i,x>=a sum_k g_ik(u_k+v_k),
    C_i=<f_i,x>=v_i+a sum_k g_ik u_k,
    u_i←u_i+4 C_i-8 D_i,
    v_i←v_i-8a C_i-4(1-4a)D_i.

These are exact real signed coordinate updates, not probabilities or an independent dynamical postulate. They retain the hidden parent return and the other sibling projections. The selected factor is a positive word of the actual sector reflections, but not just one letter of the earlier restricted alphabet of FULL star turns. The fixed site, revisits of D, the use of individual F_i, and grouping/sample times are still choices. In particular this is not a strictly once-only refinement of the primitive tree.

For i≠j, use g=-1/(q-1). Multiplying the two factors gives the following exact directed amplitude on the initial f_i:

    <f_j,U_j U_i f_i> = 16 a g(2a-1)^3 > 0,
    <f_j,U_i U_j f_i> = -64 a³ g³(2a-1) < 0.             (2)

The ratio of their absolute values is (1-2a)^2/(4a²g²)>1. At q=2 this ratio is 9; the squared-response ratio is 81. This comparison uses complete words, not just the skew part of a projection product. No universal extrapolation of the second sign to a longer full sweep is allowed: the exact control at q=3 already has some positive reverse-direction entries in the full ascending sweep. Full-sweep forward response energies exceed the reversed pairwise energies in the tested q=2,...,14, but that is only finite evidence, not an all-q theorem.

## 3. Total regional energy, not just a changed readout

Define the full child cone C_t to include edges leaving and below v.t, not the incoming edge (v,t). Use the actual drops of w_i, from MIX, G255, R249:
at generation n>=1 of the subtree beginning with t the coefficient is -rho q^(-(n-1))g_it. Elsewhere it vanishes. Thus C_t w_i=g_it C_t w_t and

    ||C_t w_t||²=rho²/(q-1)=(q-1)/q²=q a,
    <f_t,C_t w_t>=b,
    ||C_t d_t-a f_t||²=(q-1)a².

Here C_t denotes also the coordinate cone projection. The f_t support is fully inside this cone. Parent row root edges have the remaining rho share of w_i's squared norm, with their Gram equal to rho g_ij. For x in V, coordinates as in (1), put B_t=sum_k g_tk u_k. Then exactly

    ||F_t x||² = (v_t+a B_t)²,
    ||C_t x||² = (v_t+a B_t)²+(q-1)a² B_t²,
    ||rootRow x||² = a rho sum_ij g_ij u_i u_j.           (3)

For complex coordinates use squared moduli and Hermitian pairing instead. All these supports are disjoint, and the sum of the root-row and ALL q child-cone energies is ||x||². Thus the missing sector energy is accounted for, including the part in the target cone not seen by its harmonic response. No energy disappears or gets deleted by compression.

For q=2 the two-child sweep uses all admitted children. A grouped control with the same parent and admitted children is U_all=(R_E R_D)^2. In ascending order product U_1 U_0, reversed U_0 U_1. On actual normalized f_0:

| Execution | amplitude on f_1 | F_1 response energy | entire target cone | source cone | root row |
|---|---:|---:|---:|---:|---:|
| ascending | 27/32 | 729/1024 | 389/512 | 25/512 | 49/256 |
| reversed | -3/32 | 9/1024 | 65/512 | 205/512 | 121/256 |
| grouped | 3/4 | 9/16 | 5/8 | 1/8 | 1/4 |

The chosen ascending word produces actual cross-cone transfer; the entire cone energy differs, not merely its pattern of harmonic projection. Even the grouped full finite word has nonzero symmetric exchange: in general <f_j,U_all f_i>=8mu(1-mu)/q for i!=j, while its first-order simultaneous *skew* sibling entry cancels as derived previously. Do not equate first-order cancellation with absence of finite transport.

### Original newborn row contrast (no renormalized conditional read)

Let y_i=E_(v.i) h_q be the actual normalized new row-birth vector of AUTONOMOUS_BIRTH. The projection formula for w_k gives <w_k,y_i>=c_q g_ki where c_q=rho/sqrt(q(q+1)). The pairing <w_i,F_i y_i>=c_q too: insert the child root response profile, sum the common selected paths, and use sum_(d<q)h_q(d)=-q/sqrt(q(q+1)) and sum_(r>=1) rho_(q+1)(q+1)^(-(r-1))=1. For k!=i the child cone is disjoint. Hence <f_k,y_i>=kappa delta_ki with kappa=c_q/b and kappa²=(q-1)/(q+1). The difference

    y_i=kappa f_i+r_i,   r_i perpendicular to V,

follows by checking all w_k and f_k pairings; r_i is supported in C_i. Further ||F_i r_i||²=1/(q+1) from the compressed root response on h_q (its initial projected squared norm rho_(q+1)). The complete squared words fix r_i exactly. Thus the destination response and **full destination cone energy** for y_0 input are kappa² times the entries for f_0; the residual remains at source. At q=2 the ascending/reversed target-cone energies are 389/1536 and 65/1536 respectively; target harmonic responses are 243/1024 and 3/1024. This verifies coupling on a primitive row contrast rather than restricting the test to a specially normalized response.

## 4. A native phase-sensitive read and an exact exclusive-event obstruction

On q=2 take x_±=(f_0±f_1)/sqrt(2). Both initial entire child-cone and response energies are exactly 1/2 each. Their relative sign is different, not their regional energy pair. Under the SAME ascending word U_1 U_0, the full output amplitude row for F_1 is (27/32,17/32). Therefore

    ||F_1 U_1 U_0 x_+||²=121/128,
    ||F_1 U_1 U_0 x_-||²=25/512.

The target full cone energies are 61/64 and 53/256 respectively. Thus the interference in actual ordered native response execution can strongly discriminate a relative phase without G_eta or its chosen weights. It is not a measurement probability or proof of a separate stored phase being created. Here the preparation already includes the coherent relative phase. For the original birth bank (y_0±y_1)/sqrt(2), residual components are fixed and orthogonal to the active part, so the target full cone energies are 125/192 and 103/256, and harmonic response energies 185/384 and 281/1536. The same discrimination survives with the original row modes.

There is an exact upper ceiling for **every** normalized coherent input in span(f_0,f_1) under this one complete ascending word:

    max ||F_1 U_1 U_0 x||²= (27²+17²)/32²=509/512 < 1.

For the entire C_1 cone the compressed squared-norm operator is

    B=(1/512) [[389,191],[191,205]].

The diagonal entries of I-B are positive and det(I-B)=5/1024>0. Therefore I-B is strictly positive, even on complex superpositions. The exact maximum whole-cone energy is (297+sqrt(44945))/512 <1. No input in this particular two-channel bank is sent wholly into the destination cone by this word. Same statement for the harmonic response. This is not a theorem about other words, longer execution or arbitrary preparations; for example an arbitrary unitary can map one prepared vector into an orthogonal record sector. It also does not replace the two-cone invariant-ladder obstruction for the separate polar flow of AUTONOMOUS_BIRTH. The present result concerns actual ordered projection words.

## 5. Exact local generator of the complete grouped native word

Let K=E D-D E and s=sqrt(mu(1-mu)), theta_q=4 arcsin(1/q). On each active pair, in the orthonormal frame (w,h) with h=(mu w-Ew)/s, K w=-s h. Outside the crossing space D and E commute. U_all=(R_E R_D)^2 has the two-dimensional angle of magnitude theta_q (0<theta_q<=2pi/3<pi) and equals I on the commuting complement. Its **principal real skew logarithm on the entire carrier** is exact:

    L_q=log(U_all)=-theta_q K/s,
    (U_all-U_all*)/2=-4(1-2mu)K.                        (4)

The raw skew part of the one chronological parent-then-child product has the opposite sign, 2K. The first complete near-identity double word instead has sign -K, not +K. This is a fixed orientation comparison at the same actual parent/child order; reversing complete chronology also reverses the logarithm. In particular the row blocks of the earlier positive T assembly (taken from +K) alone cannot be identified with the small generator of this full squared word without changing sign convention/sampling. A negative sign relation in one *specified* time coarse graining does not prove a global negative eta or negative energy. The logarithm is determined without a fit once the local word and its tick have been specified. The zero complement and changing q preclude identifying its polar factor with the previous global J0.

### All admitted children, any one-sweep ordering

A crucial comparison is the full ascending sweep of independent U_i factors rather than leaving out most children. Write H_i for the isometric two-coordinate embedding with orthonormal columns w_i,(f_i-bw_i)/sqrt(1-a). Let H concatenate all H_i, and A_i the corresponding 2x2 matrix U_i-I. For i≠j the cross Gram between two planes is diagonal with entries g_ij and -a g_ij/(1-a); the mixed entries vanish. Consequently

    ||H||²<=2,
    ||M_<||<=1,

where M_< is the strictly lower block triangular part of H*H in ANY sweep order. The first bound follows from the two tight-frame Gram spectra (q/(q-1) and 1/(1-a)); the second from row/column sums of block norms <=1 (Schur/Cauchy-Schwarz bound). This remains valid as q increases, without demanding the planes be mutually orthogonal.

If U_sweep=U_(last)...U_(first), the exact successive increment coordinates obey

    y_i=A_i (H_i* x + sum_(j before i) H_i* H_j y_j).
    U_sweep x=x+H y.

Hence for block diagonal A, y=(I-A M_<)^(-1) A H*x (finite triangular inverse). The norm of A is d_q=4sqrt(a(1-a))<4/q. For q>=8, d_q<1/2 and the Neumann bound gives

    ||U_sweep-I-sum_i(U_i-I)|| <= 2 d_q²/(1-d_q) <= 64/q².

The individual exact rotation formula gives

    sum_i(U_i-I)=-4(1-2a)K-8a(1-a) H H*.

Using ||K||=s<1/q and ||HH*||<=2, its difference from -4K is <=17/q² for q>=8. Similarly U_all-I differs from -4K by at most 9/q², using mu=1/q² and the grouped two-plane formula. Thus

    ||U_sweep-U_all|| <= 90/q²       (q>=8),             (5)

uniform over all permutations of the actual admitted children, on the full carrier. These constants are deliberately conservative; they are not fitted parameters. The independent matrix controls explicitly test (4) and (5). In particular all these sweeps share the same first-order generator in operator norm; directional finite energy transfer is real but an ordering correction cannot be inserted as a leading generator under this single-sweep scale. Both grouped and serial near-identity words have principal logs for sufficiently large q; the power series log(I+X)=X+O(||X||²) gives their logarithms -4K+O(q^-2) uniformly. Compare also the prior moving-chart clock and the ambiguity of repeating words more times.

### No nontrivial local fixed-carrier leading limit on fixed root-edge inputs

Use the existing quantitative MIX estimate for a fixed admitted root edge e_(v,i): ||w_i+e_(v,i)||=sqrt(2/q), and the hidden unit h_i=(mu w_i-Ew_i)/s has ||h_i+e_(v.i,q)||=O(q^-1/2). Here e_(v.i,q) is the NEW child edge, changing with q. By (4), L_q/ theta_q sends w_i to h_i, has norm one and so

    ||(L_q/theta_q) e_(v,i) - e_(v.i,q)||=O(q^-1/2).    (6)

The fresh edges form an orthonormal sequence on the same fixed omega carrier. Thus the normalized COMPLETE native logarithm has norm-one forward signal escaping weakly to zero on every such fixed root input, and no strong limit there. Any scalar rescaling c_q L_q which converges strongly on a fixed root edge must send it to zero: if |c_q|theta_q is unbounded the norm cannot converge; otherwise the weak limit is zero, and convergence in norm would force vanishing norm. For all individual-child sweeps the same obstruction follows from (5), log expansion and theta_q asymptotic to 4/q; their normalized logarithms differ by O(1/q) in operator norm. This is stronger than the earlier obstruction for the tail of selected forward blocks: it uses the full actual local word and all hidden modes.

A scalar factor alone cannot turn these fixed-root cofinal one-sweep generators into the proposed nonzero autonomous Response generator on the fixed carrier. This does not exclude accumulated early widths, moving comparisons that identify fresh modes, a different schedule with compensating higher-order interactions, or simultaneous global interaction of different rows. Nor does it prove every possible native global dynamics is trivial. On a given finite width the exact word has a perfectly well-defined local group interpolation; whether and how the primitive construction executes it remains the open selection question.

## 6. Primary sources and independent comparison

- P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, DOI 10.1090/S0002-9947-1969-0251519-5. Consulted the reproduced original text (https://paperzz.com/doc/8683378/two-subspaces); AMS PDF inaccessible through the retrieval tool. Its generic-position decomposition of two orthogonal projections is the related general geometry; our individual-sibling reduction and concrete coefficients come from the CNNA crossing identities, not this external result.
- G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and Estimation*, original arXiv:quant-ph/0005055v1 (15 May 2000), https://arxiv.org/html/quant-ph/0005055v1, Lemma 1 and equation (2). The specified reflections preserve an active two-dimensional space and repeated products change amplitudes. The method assumes an algorithm and a specified good-state oracle/measurement interpretation. It does not justify choosing an omega word or declaring an exclusive event from the squared norms. The current finite comparison is derived independently by direct reflection multiplication.

## 7. Implementation and result

Use `OPENBLAS_NUM_THREADS=1 python3 control-native-star.py >control-native-star-result.json`. Python checks full rational Gram words versus (1), exact cone and root energy balances, two-child formula (2), complete ordered-sweep controls (including failure of reverse sign extrapolation), q=2 coherent states and strict exclusive-record bounds. An independent Euclidean construction with explicit Helmert columns tests the actual matrix reflections, their sampled log, order bounds and projected amplitudes. Final checks: 20,912 exact rational arithmetic assertions and 8,906 matrix/numerical checks passed; maximal independent numerical residual <=6.281e-13 (rounded upwards, including the matrix logarithm). Finite tests are consistency checks, not a proof of infinite convergence. All source hashes bound in source-native-star.tsv.

Formal reuse target for later registered claim: StarCompressionDraft.one_column, single_rank, compression and CrossingSpanDraft.crossing_child to reduce pairs; derive the rational d_i/F_i Gram recurrence first, prove the q=2 identities by controlled exact arithmetic in the existing scalar layer, then separately prove the all-q analytic norm/log statements. No new Lean candidate or audit module here, no Lean/lake available in this scratch environment, no candidate_ready or proof-closure claim. The actual register status has not been changed.

**Conclusion.** The actual directed response algebra has a signed, finite, phase-sensitive inter-cone transfer once the ascending two-child schedule is specified. We do not need the artificially chosen G_eta for this witness. But the execution schedule is not recovered from orientation alone: the grouped alternative, the different normalized sign of the principal sampled generator, and the escaping fixed-carrier limit expose the missing steps. The nearest constructive next target is to retain the finite signed return (or its order-sensitive remainder after common leading motion) as q grows and transport it with one native justified observer comparison, not choose independent per-target repetitions or discard displaced energy. This must preserve the evidence of actual order and account for all competitors; otherwise the measurement problem remains unsolved.
