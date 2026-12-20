# Construction order, simplex birth and the sign of the retained reference

Analytical follow-up to proposed CL-293/294; reuse existing CL-211–213 and CL-247–252. No new catalogue ID, acceptance or kernel certificate. Response definitions and order theorems read from CNNA revision 536b6c09ef278c67e2a23bbfa132dc1b8ef9ab55 with verified Git blob hashes. This supplements, does not close, ancestral_steering. The previous generator comparison used only the admitted response filtration starting with two labels. The user's hypothesis retains the primitive history all the way from one label.

## 1. Which simplicial and which tree order?

Native Geometry.lean, gram_P_offdiag/gram_P_diag (216–231), derives the regular (b-1)-simplex after eliminating a star center; before elimination the center and b child points form an orthogonal b-simplex. effective_edge_not_primitive (264) explicitly rules out identifying its effective sibling edges with primitive parent-child edges. The local simplex on child labels A_b={0,...,b-1} has exactly binom(b,k) faces with k vertices (dimension k-1). The ordinary b-ary tree has b^k words of length k. A concrete combinatorial bridge is the quotient of ordered length-k words of DISTINCT selected sibling labels by permutations. Each face has k! insertion histories, or one strictly increasing representative. This does not identify all primitive descendants with faces: repetitions are excluded, and full inclusion requires deletion of any symbol, whereas prefix history has only one immediate predecessor. The actual all-terminal abstract complex uses any finite address set (TerminalFaces.lean 100–111; AbstractTerminalComplex.lean faceResp_enum_indep). It is not limited to sibling faces. A rank-preserving automorphism of a face inclusion poset cannot exchange a vertex and an edge: rank equals the length of a longest inclusion chain from the empty face. Yet incidence_not_recover (BarycentricRealization.lean 678ff.) exchanges two address-vertices of different primitive word depths, preserving all abstract face inclusion but not parent relation or resistance. Thus face rank, word depth, order of label admission, and dynamical execution are distinct types of order.

For strictly increasing width b, keeping all A_b, including b=1, fixes every label (A_{b+1} minus A_b = {b}). If observing only b>=2, the transposition of 0,1 remains legal. The existing conditional weight scheme starts with this latter symmetry, not full construction order. If full b=1 marked geometry retained, local swaps at 0,1 are NOT history automorphisms. The eliminated singleton response itself is zero, so retention of the marked admission is distinct from seeing it in the final DtN matrix.

For a nonempty face F with k vertices the exact native respP on child coordinates is

    L_F = diag(1_F) - (1/k) 1_F 1_F^T
        = (1/k) sum_{i<j in F}(e_i-e_j)(e_i-e_j)^T.

See ResponseP.lean 28–38, 56–57. Second equality follows entrywise (diagonal (k-1)/k, off-diagonal -1/k). Rank is k-1; all higher-face responses at this star are determined by pair relations. Singleton response has no contrast. This is a linear dependence result for one local response, not a no-go for independently stored history, multipartite dynamics or exterior forms. There are 2^b-1 nonempty faces but only b-1 contrast dimensions on the full star's retained terminal response; independent Hilbert axes for every face would require a new realization, not simply the face poset.

## 2. A signed birth channel from the next child

In the comparison coordinate space ell²(children), L_b=L_{A_b} is an orthogonal projection. L_b<=L_{b+1}, and L_{b+1}-L_b is the projection onto the unit

    h_b = sqrt(b/(b+1)) e_b - (sum_{j<b} e_j)/sqrt(b(b+1)), b>=1.

No negative root chosen: h_b=(L_{b+1}-L_b)e_b / ||(L_{b+1}-L_b)e_b||, with e_b the positively oriented new child coordinate. Thus the local sign is fixed relative to the existing oriented edge. All h_b are pairwise orthogonal and L_b tends strongly to I on ell²(children), since ||(I-L_b)e_j||=1/sqrt(b) for b>j, and the coordinate span is dense. This is a direct local simplex construction with no physical time. Nested projections commute, so their mere ordered product of reflections cannot create a nontrivial continuous rotation (see prior order/REFINEMENT). Orientation of a direction and the execution of a coupling between directions are different.

Native Phase3_0148/GenesisResponseOrder.lean p3go_response_cone_iff and p3go_response_cover_parent recover descent and unique parent from absorption. Native Phase3_0174/GenesisDtNOrientation.lean ff_dtn_order_retained_by_history (340ff.) for i<j proves same final DtN after both insertions, distinct intermediate DtN, signed wedge readings +1 and -1 for the two orders. Earlier Phase3_0014/DirectedCoupling.lean and Phase3_0021/BirthSchedule.lean instantiate ordered skew coupling and match consecutive arity births (see order/SIGN.md). These are actual native precedents for the positive directed subtraction. The order witness is a retained signed difference; static energy/spectrum need not distinguish both signs. The prior first_birth_rigidity uses stationarity and its signed seed on the actual native pair space, not every extension.

## 3. Concrete bridge to the previous Wold +/- reference (conditional)

Use the weights already selected in GLOBAL_TIME, including w_0²=w_1²=1/8; s_b=sum_{j<b}w_j², s_1=1/8, s_b=(1-1/b)² for b>=2, s_infty=1. The row wandering space is w^perp. Put w^{(b)}=sum_{j<b}w_j e_j. Its nested subspaces are Q_b ell² = {x : supp x subset A_b, <w,x>=0}, where Q_b=Pi_b - |w^{(b)}><w^{(b)}|/s_b. The projections are nested and tend strongly to Q=I-|w><w| because Pi_b→I and w^{(b)}→w in norm. The rank-one successive increment is oriented by its newest label:

    v_b = (sqrt(s_b) e_b - w_b w^{(b)}/sqrt(s_b))/sqrt(s_{b+1})
        = (Q_{b+1}-Q_b)e_b / ||(Q_{b+1}-Q_b)e_b||.

The squared norm is (s_b+w_b²)/s_{b+1}=1; w is orthogonal to v_b; older v_c are supported in A_b and orthogonal to w^{(b)}. Completeness follows by the strong limit. The real Wold row therefore has this exact countable birth frame, without a new carrier or freely chosen scalar. This is the weighted analogue of the local native L_b increments, NOT an assertion that Q_b equals the original R249 harmonic-sector projection.

The actual earlier reference has u_-=(e_0-e_1)/sqrt(2) and u_+=Q(e_0+e_1)/sqrt(3/2). Thus

    u_- = -v_1,
    u_+ = -sum_{b>=2} alpha_b v_b,
    alpha_b = w_b/(sqrt(3 s_b s_{b+1})) > 0.

The coefficient follows by pairing v_b with e_0+e_1, using w_0+w_1=1/sqrt(2). Parseval is explicit: alpha_b²=(1/s_b-1/s_{b+1})/3, so sum_{b>=2} alpha_b²=(4-1)/3=1. In particular alpha_2²=7/12. The previous plus-reference is the prescribed coherent combination of later births, not just another arbitrarily signed mode.

Apply the earlier adjacent birth pairing prescription to this ordered weighted frame: J_birth v_(2k+1)=v_(2k+2), J_birth v_(2k+2)=-v_(2k+1), k>=0. This is a selected transfer of the EXISTING native rule to a NEW (weighted Wold) frame, not a proof native Ω executes that transfer. J_birth is real skew, isometric, J_birth²=-I on W and has the unique sign for its specified positive forward columns. Wold lift gives a skew operator preserving H,J0; it changes old G since it connects u_- and u_+. Exact signed cross element:

    <u_+, J_birth u_-> = alpha_2 = sqrt(7/12).

For comparison let G_eta=H(B+i eta J_birth), as in STEERING but with this on-row birth coupling rather than the cross-row R. It is positive for |eta|<=1/7 since B>=6/7 and ||iJ_birth||=1. No new physical parameter is derived; eta magnitude is taken from the old B split for testing only. Reflection of the sign still gives a mathematical alternative unless the forward coupling is required. The actual original siblings have current-row components f0(E)(sqrt(3/8)u_+ ± u_-/sqrt(2)); all ancestor components are in other rows and J_birth acts by rows. For Z=(4sqrt(3)/7)(|u_+><u_-|+adjoint), the old HB part has zero initial real read derivative. Since -iG_eta=-i HB+eta H J_birth, the derivative of the unscaled cross read is 2 eta E alpha_2 (1/2-3/8) f0². With integral E f0²=8/(3pi),

    d/dt <Z>_(0) = 4 sqrt(7) eta/(21 pi).

This is the SAME slope for both siblings, rather than opposite as in the swap-covariant ancestor law. For eta=+1/7 the slope is +0.0229161577876 in the mathematical time units. It is an order-dependent bias toward the chosen earlier label, not a symmetric spontaneous event selector. The swap at 0,1 changes v_1 sign, leaves later v_b fixed, and does not commute with the first birth pair. Absolute label order, if physically retained, changes the invariance requirements of CL-293.

## 4. A precise sign witness for the earlier ancestor law

Keep the even return R of SYMMETRY with b=A_e(a), p=p(a)>0, and sigma the sign of the first edge along the return. In the ordered frame from section 3,

    <v_{2,a}, R v_{1,b}> = sigma p alpha_2.

Indeed v_{1,b}=-u_{-,b}, while <v_{2,a},u_{+,a}>=-alpha_2. For the existing comparison -iG_eta+iG=eta H(R-R*), the term between these distinct ancestor/descendant rows therefore has, per E>0,

    <v_{2,a},(-iG_eta+iG) sigma v_{1,b}> = eta E p alpha_2.

R* vanishes on the minus source. Thus a verified positive signed forward-return matrix element in the HISTORY-preserving native construction would select eta>0 without selecting by final spectrum. If the measured native value is negative it selects eta<0; if zero, this return law does not reproduce that native transition. The first_birth_rigidity already supplies an analogous seed in a different native pair space. There is NO demonstration of native ancestry transfer for these weighted Wold directions. The criterion requires actual ordered transport, not introducing it as a premise and calling eta derived. Nor does adjacency of the new birth modes by itself imply the even-distance stopping law R.

## 5. Strong-limit negative control using actual full-star projection

Existing order/SIGN, CLOCK, TRANSPORT and passages/TAIL distinguish the moving chart from ambient strong limits. The ordered construction has a direction but the naive fixed-vector execution may lose its clock. Here is the full-star (sum of child sectors) tangent version, using the existing MIX and STAR formulas (not the single-child lambda of CLOCK).

Use e=e_{a,i}, rho=1-1/p, mu=1/p², D=P_{a,p}, E=sum admitted child sectors at p+1, W=(2D-I)(2E-I). Here E denotes a projection, not spectral energy. This algebraic product executes E first, D second; the chronologically older-first comparison is W^{-1}. In the orthonormal active pair w=w_{a,i}^p, h=(mu w-Ew)/sqrt(mu(1-mu)), W has rotation matrix with diagonal 2mu-1, lower-left 2sqrt(mu(1-mu)). The root edge orthogonal to E has active coordinates (-rho,-rho sqrt(mu/(1-mu))). The other component is fixed by W² by MIX §4. Direct matrix calculation gives

    (W²-I)e = 4 rho [mu w + sqrt(mu(1-mu)) h],
    ||(W²-I)e|| = 4 rho/p,
    (W^{-2}-I)e = 4 rho [mu(3-4mu) w + (4mu-1)sqrt(mu(1-mu)) h].

The exact fresh-edge coefficient <f_p,h>=-rho p²/((p+1)sqrt(p²-1)), f_p=e_{a.i,p}, is from MIX §2, while <f_p,w>=0. Therefore <f_p,(W²-I)e>=-4rho²/(p+1). For inverse double the coefficient is this times (4mu-1), positive for p>=3 and zero for p=2. The sign of the latter respects its reversed word, not a reversal of counting p. Since w→-e and h+f_p→0 in norm, the two rescaled tangents satisfy

    ||p(W²-I)e + 4 f_p|| → 0,
    ||p(W^{-2}-I)e - 4 f_p|| → 0.

Distinct p have orthogonal fresh edges. Both tangents tend weakly to zero, with norm tending to four, thus neither yields a strong infinitesimal generator on this fixed edge at scale 1/p. Any scalar time step with p*step→finite nonzero has the same obstruction. This generalizes the prior single-child escaping-chart control, not a no-go for accumulations, moving observations, differently scaled histories or the conditional global phase dynamics. The separately established ordered single-passage rigidity in passages/TAIL rules out a nontrivial divisible strong limit for that *specific* history class. No extrapolation to all ordered constructions.

## 6. Review scope and next test

The full order fixes labels, supplies intrinsic directed face growth and a local positive signed seed. It does NOT turn an ordered family of resolutions into an autonomous time group. Carry the normalized signed newborn contrast into the ancestor-return channel with a native order-preserving transfer; measure the signed matrix element of section 4 and compare with its opposite and with omitted-mode/strong-limit controls. Reuse earlier CL-211–213 and CL-247–252; attach these tests to proposed CL-293/294 before candidate assignment, rather than reserve further IDs. Section 3 uses conditional weights from GLOBAL_TIME and adapts the adjacent pairing schedule from existing source; no native identification, physical time, unique detector event, Born interpretation or dynamics selection is established. Source verification and finite matrix checks do not replace independent review/Lean or the exact current publication gate.

The external bibliographic comparison attempted Kato (1950) and Halmos (1969); metadata was found, but the original full Halmos paper could not be retrieved via web, so no external theorem is invoked. All essential steps here use the actual CNNA source and explicit calculations.
