# Stationary responses and the continuous frequency band of the binary ordered flow

> **Open analytical extension, CR-chatgpt-6dd24a86f5254392a427ef7aa10f17b7.** This earlier ChatGPT working note is supplied for scrutiny of the global model. The candidate covers only the finite and algebraic results listed in [the report](REPORT.md). The numerical rerun in spectral.log tests selected identities. It cannot certify the spectral or scattering limit.


This is an analytical continuation of [RESPONSE_ELASTICITY.md](https://github.com/antaris82/CNNA-Research/blob/1f82099563a6c02ef8b66bfff1ab4f05f2dff969/knowledge/reports/PAPER_H/ancestral_steering/RESPONSE_ELASTICITY.md), sections 1–4, pinned at `1f82099563a6c02ef8b66bfff1ab4f05f2dff969`. The spectral argument and infinite-dimensional conclusions below are mathematical derivations in the ordinary Hilbert realization. They have no Lean kernel certificate here.

We keep the same selected binary tree of centers below an observation vertex a, the full ternary response tails, and the same complete ascending two-child word at every center. The real edge carrier is complexified for spectral calculations. All stated frequencies refer to the dimensionless parameter in that paper's additive skew comparison. Varying arities, ancestors above a and a derivation of the execution rule are outside this calculation.

## 1. The active coordinates and a local fixed direction

On the center space of square summable coefficients define two isometries

    S δ_v = (δ_(v0)+δ_(v1))/√2,
    T δ_v = (δ_(v0)−δ_(v1))/√2.

Their ranges are orthogonal and span the complement of the root vector. Let H map each basis vector to its unit ternary birth harmonic H_v at v, and let F map it to the full transmitted response f_v. Here H denotes harmonic synthesis. We reserve the letter h for the positive frequency operator below. From the preceding response calculation,

    F = H (I−S/√2)^(-1)/√2,
    Q = (F*F)^(-1) = 2I−√2(S+S*)+SS*.

F maps the center space boundedly and invertibly onto the range of H. Define

    D=FT,    M=FS,    e_v=(2w_(v,0)−D_v)/√3,    E δ_v=e_v.

The earlier full-profile pairings give ⟨w_(v,0),f_u⟩=⟨D_v,f_u⟩/2 for all u. For a strict descendant the two expressions have the same first-label sign and the same geometric attenuation. At or above v the two sibling terms cancel. Hence E is orthogonal to H. The D_v are orthonormal by cancellation of the two lower sibling slots at distinct comparable centers and by disjoint support otherwise. Using the orthonormality of the w_(v,0) and the displayed pairing, E is isometric. The same calculation verifies that the grouped two-dimensional spaces span(e_v,D_v) are mutually orthogonal. M_v is orthogonal to this plane at v, though it can meet other centers' active spaces.

In the local orthonormal basis (e_v,D_v,M_v) the two relevant parent and child vectors are

    w_(v,0)=(√3,1,0)/2,    w_(v,1)=−w_(v,0),
    z_(v,0)=(0,1,1)/4,    z_(v,1)=(0,−1,1)/4.

Here z_(v,i)=f_(vi)/√8. Inserting these vectors into the exact child factors in RESPONSE_ELASTICITY (5) and multiplying in the order U_1 U_0 gives the complete word W_v. Changing to the rational coordinate frame (√3 e_v,D_v,M_v), with metric diag(3,1,1), gives

    16 W_v = [  1   9   −2 ]
             [−18  −2  −12 ]
             [−21   3   10 ],

    J_v = (32/5)(W_v−W_v*)/2 = [ 0   3   1 ]
                               [−9   0  −3 ]
                               [−3   3   0 ].

The adjoint here uses the stated metric. These matrices describe the three local coordinates. On their orthogonal complement W_v is the identity and J_v vanishes. The column (−1,−1,3) is fixed by W_v and is killed by J_v. Locally J_v³=−39 J_v. The isolated center frequency 5√39/32 is a useful scale to compare with the infinite coupled spectrum.

On the whole carrier write J_0=(32/5)K for the rescaled skew sum of the preceding paper and set

    A=√3 E−3D,    B=3D+M=FL,    L=3T+S,    R=TS*−ST*.

The local formula implies

    J_0 = A B*−B A*
        = √3(E L*F*−F L E*)−3 F R F*.                         (1)

These identities sum strongly because the synthesis maps are bounded. The combined map (x,y) ↦ Ax+By is bounded below. Orthogonal projection to the E coordinates first bounds √3‖x‖ by the norm of the sum. The remaining term By then controls ‖y‖ because L*L=10I and F is bounded below. In particular

    ker K = ker A* ∩ ker B*.                                    (2)

The local terms cannot cancel each other to give additional zero modes. Every vector in (2) is fixed by each complete W_v, as seen from the local column above. The converse follows by summing the skew parts. The conclusion about complete words makes no assumption that the individual one-child factors preserve all of these modes.

## 2. A stationary family and a branch-by-branch obstruction

Write C δ_v=δ_(v0)+2δ_(v1), so C*C=5I and L*C=0. Apart from the orthogonal complement of the ranges of E and H, all stationary vectors are described by

    c=F*ψ ∈ ker L* = span(δ_a) ⊕ ran C,
    E*ψ=√3 T*c,    ψ=√3 E T*c + √2 H(I−S*/√2)c.               (3)

Indeed the first two equations are exactly (2), and F* inverts the last H term. Taking c=δ_a gives a multiple of H_a. Taking c=Cδ_v/4 gives a unit vector

    Z_v = [√2(H_(v0)+2H_(v1)−3H_v/2)−√(3/2)e_v]/4.            (4)

Its norm follows from orthogonality of E and H. This is a genuine response supported in the cone at v, including the full harmonic tails. Its two direct child pairings with f_(v0), f_(v1) are 1/4 and 1/2. Both child cones therefore carry nonzero energy indefinitely. In particular a conserved response need not indicate a unique branch. For any sequence of the complete words the coherent amplitude along every Z_v equals its initial value.

There is an additional obstruction for the unit birth-row inputs y_i supported on the outgoing row of a.i with the balanced ternary label vector (−1,−1,2)/√6. Direct profile pairing gives

    H*y_i=√(2/3) δ_(a.i),    E*y_i=0.

For the first identity all earlier uniform tails cancel by balancing. For the second, the only nontrivial ancestor check is 2⟨w_(a,0),y_i⟩=⟨D_a,y_i⟩=(−1)^i/√6. The binary contrast at a.i pairs to zero because the first two y_i entries are equal. Thus

    r_i=y_i−√(2/3)H_(a.i)

has squared norm 1/3, support in that child cone, and zero pairing with every active w and f. Each individual factor fixes it. Write P_i for the entire outgoing edge cone projection below a.i, omitting the incoming edge. For x=b_0 y_0+b_1 y_1 under any of those individual factors, complete words or exp(tK), Cauchy–Schwarz gives

    ‖P_i x(t)‖² ≥ |⟨r_i,x(t)⟩|²/‖r_i‖² = |b_i|²/3.           (5)

Both cone shares remain at least 1/6 on equal-amplitude row preparations, regardless of relative phase. This result uses a fixed binary view throughout. Increasing the arity can expose the residual to further operations.

## 3. Exact stationary projection for the full sibling inputs

Let P_0^stat denote the orthogonal projection onto ker K. It differs from the coordinate cone P_0. For x=b_0 f_(a0)+b_1 f_(a1), set

    d=7+2√19,    k=8(b_0+2b_1)/d,    β=(8−√19)/15,
    u=(I−βC)^(-1)δ_a.

The series for u converges in norm since √5 β<1. If Z synthesizes (4) and Z'=(I−|H_a⟩⟨H_a|)Z, the exact projection is

    P_0^stat x = k Z' u,
    ‖P_0^stat x‖² = 2 |b_0+2b_1|²/d.                           (6)

To prove this, (3) spans the whole kernel inside E and H, and x is orthogonal to H_a as well as to the untouched complement. The ranges of Z and Z' are closed because (4) gives E*Z = E*Z' = −(√(3/2)/4) I, hence both maps are bounded below. Direct multiplication gives

    Z'* Z' = I−(3/16)(C+C*)−(9/32)|δ_a⟩⟨δ_a|,
    Z'* x = (b_0+2b_1)δ_a/4.

Now u=δ_a+β C u and C*u=5β u. The identity 15β²−16β+3=0 yields Z'* Z' u=(d/32)δ_a. These are precisely the normal equations for (6). The squared norm follows by pairing with x.

Let P_row be the projection to the outgoing root row. Put c_0=1 and c_1=2. The static component has the following exact regional distribution:

    ‖P_row P_0^stat x‖² = |k|²/16,
    ‖P_i P_0^stat x‖² = |k|² [1/64+c_i²(2+√19)/80].             (7)

For verification write p=√(3/2)/4, q=√2/4, using q here only as a coefficient. From (4),

    Z'u=−p e_a + ∑_(i=0,1) c_i [−pβ E u_i+q(1−3β/2)H u_i],

where u_i is a copy of u rooted at a.i. Each bracket has support within its own cone and is orthogonal to e_a, hence also to its restriction to that cone. The root-row squared norm of e_a is 2/3, as w_(a,0) has row mass 1/2 and D_a has zero root row. Its two cone shares equal 1/6 by exchange symmetry. Each bracket has squared norm

    [p²β²+q²(1−3β/2)²]/(1−5β²) = (2+√19)/80.

The sum of the three regions in (7) equals (6), including all omitted-label tails of the ternary profiles.

## 4. Absence of nonzero square-summable normal modes

The next two sections concern the specified autonomous sum (1). They need the infinite tree. A finite truncation generally has recurrent nonzero normal modes.

Use the complexification and the self-adjoint operator D_0=−iJ_0. For any eigenvalue ω≠0, put x=E*ψ and c=F*ψ. The eigenvector belongs to the orthogonal sum of the ranges of E and H. Using (1) gives

    iω x=√3 L*c,    iω Qc=−√3 Lx−3Rc.

Eliminate x to obtain the self-adjoint quadratic pencil

    P(ω)c=0,    P(z)=z²Q−3LL*−3izR.                             (8)

An orthonormal basis of the center space consists of all words in S and T applied to δ_a. At each depth this follows from orthogonality and completeness of the two child columns. Write c_v for the coordinates in this word basis, with the empty word denoted by ∅ and children obtained by prepending S or T. These coordinates are a change of basis within each finite level. A word beginning in S or T does not represent a single primitive branch.

Set b=2ω² and h=√2ω². The root equation is b c_∅−h c_S=0. At each pair of children the equations read

    N(ω) [c_Sv,c_Tv]^t − h [c_v+c_SSv,c_STv]^t = 0,

    N(z) = [ 3z²−3      −9+3iz  ]
           [−9−3iz       2z²−27 ].

For every suffix v let the restriction c^(v) have coordinates c^(v)_w=c_wv. All nonroot equations are retained. Hence

    P(ω)c^(v) = r_v δ_∅,    r_v=b c_v−h c_Sv.

Self-adjointness between any two restrictions gives r_v conjugate(c_u)=c_v conjugate(r_u). If one coefficient is nonzero this yields one real λ with r_v=λc_v for all v. If c_∅≠0 its equation forces λ=0, and c_Sv=√2 c_v at every site, impossible in square-summable coordinates. If c_∅=0, any zero c_v forces c_Sv=c_SSv=0. The first equation of its child pair then forces c_Tv=0 because −9+3iω≠0. Induction yields c=0. Either way there is no nonzero eigenvector, since x is then zero too.

## 5. Continuous frequency band and weak local relaxation

We give details about the spectral type because absence of eigenvectors alone would only provide decay in suitable time means. On the active comparison space ran E ⊕ ran H the invertible coordinate map X(x,c)=Ex+FQc gives

    X*(zI−D_0)X =
        [ zI        i√3 L*    ]
        [−i√3 L     zQ−3iR    ].

Its lower Schur complement after eliminating the first block is P(z)/z. For Im z>0 the imaginary part of this latter operator is (Im z)(Q+3LL*/|z|²), bounded below by a positive constant times the identity. The same bound holds on every compression. All inversions and eliminations below are therefore valid in the upper half-plane. In particular the root diagonal of P(z)^(-1) is nonzero, as the imaginary part of z P(z)^(-1) is strictly negative.

Use b=2z², h=√2 z² and let m(z) be that root diagonal. Define the descendant contribution r(z)=1/m(z)−b. Cutting the root and grouping its two children leaves two copies of the original restricted problem with their root block bI replaced by N(z). Eliminating both sets of strict descendants changes this child block to N(z)+r(z)I. The coupling back to the root uses only the first child with coefficient −h. Thus

    r=−h² [(N+rI)^(-1)]_(1,1).

Multiplying by the determinant and setting y=z² gives

    r³+(5y−30)r²+(8y²−96y)r+4y³−54y²=0.                      (9)

Eliminating the descendants below any finite number of complete levels adds the same r to the diagonal of each final vertex. All entries of P(z)^(-1) on those levels are rational functions of z and r. The block inverse above then shows that the resolvent of D_0 against vectors (X*)^(-1)w with finitely supported w has algebraic scalar entries. Such vectors form a dense subspace.

For clarity, the following spectral arguments use the ordinary complex Hilbert spectral theorem. Away from the finite set of branch points and poles of each scalar algebraic resolvent, the upper boundary branch extends analytically across a small real interval. The measure on that interval is absolutely continuous, with density equal to minus the imaginary boundary value divided by π. Indeed for any continuous compactly supported test function inside the interval, integration against the negative imaginary resolvent divided by π convolves the test function with the Poisson kernel of width Im z. Its limit integrates the test function against the original spectral measure. On the interval analytic extension also gives locally uniform convergence to the stated density. Any remaining singular part is supported on a finite set and consists of atoms. Section 4 excludes every nonzero atom. Density of the tested subspace gives the same conclusion for all vectors, since a spectral projection vanishing on a dense set vanishes identically.

The discriminant in r of (9) is

    36 y² (2y³−263y²−1656y+68400).

The cubic in parentheses has one negative root and two positive roots y_1 and y_2. This follows by sign changes on (−19,−18), (13,14) and (135,136). For real nonzero frequencies outside y_1<ω²<y_2 all three algebraic roots are real, apart from the isolated endpoints where some coincide. Real r makes the finite reduced matrix Hermitian at every regular real point. Its scalar resolvent values are real, so no continuous spectrum occurs there. Inside either open frequency interval the discriminant is negative and nonzero. The upper branch of r is consequently either real throughout that interval or nonreal throughout it. Simple roots stay distinct, and the monic cubic prevents poles at finite regular points. The real option on both intervals would force D_0=0 by the absence of all nonzero atoms and the spectral theorem. Equation (1) excludes this because L is bounded below and F is injective. Complex conjugation on the original real carrier sends D_0 to −D_0, so its spectrum is symmetric. Both intervals therefore carry the nonreal branch, and the root resolvent z/(b+r) has nonzero imaginary part throughout each interval. This proves that the continuous spectrum fills both closed bands.

The positive frequencies of the original K on its moving part are exactly

    [(5/32)√y_1, (5/32)√y_2] = [0.582377435…, 1.820454616…].

The isolated-center frequency lies in this band. There is a spectral gap between the stationary subspace and the band. The full flow has no nonzero square-summable periodic eigenmodes or adjustable undamped single-frequency resonance. The continuous band can support interference. This computation does not determine the response to an external periodic driving term.

For each pair of test vectors the moving spectral measure is absolutely continuous with an integrable density. Its Fourier transform vanishes at large |t| by approximation in L¹ by step functions. Consequently

    exp(tK) x  ⇀  P_0^stat x      as |t| tends to infinity.       (10)

This is weak convergence. The norm of the moving part stays constant. On each finite-dimensional read the convergence holds in norm. On each whole cone weak lower semicontinuity of the norm yields

    liminf_(|t|→∞) ‖P_i exp(tK)x‖² ≥ ‖P_i P_0^stat x‖².         (11)

The right side is exactly (7) on the sibling inputs. For x_±=(f_(a0)±f_(a1))/√2 the values are

| Input | Stationary fraction | Root-row limit | Cone 0 lower bound | Cone 1 lower bound |
|---|---:|---:|---:|---:|
| x_+ | 0.57259930 | 0.07285999 | 0.11087686 | 0.38886245 |
| x_− | 0.06362214 | 0.00809555 | 0.01231965 | 0.04320694 |

The bounds exclude late concentration of the entire energy in a single sibling cone for these two preparations. More generally the same obstruction applies whenever b_0+2b_1≠0. On the cancellation line b_0+2b_1=0 equations (6) and (7) give zero and leave the full cone distribution undecided. Equation (5) addresses a different pair of original row preparations and holds at every time. Neither of these tests prescribes what counts as an actual macroscopic detector event.

## 6. Hamiltonian interpretation and scope

On the orthogonal complement of the kernel set h=√(−K²) and J=K h^(-1). The gap makes h^(-1) bounded there. Then J²=−I, J*=−J, [J,h]=0, and K=Jh. Choosing multiplication by i to be −J gives the positive frequency representation exp(−ith). The stationary sector remains separate. This construction alone selects no complex structure on that sector. On the moving part the real form Ω(u,v)=⟨Ju,v⟩ is symplectic and Ω(v,Kx)=⟨v,hx⟩ is the differential of ⟨x,hx⟩/2 in direction v. This convention places the Hamiltonian vector field in the second argument. Differentiating the same first-order flow gives x''=−h²x. A quadratic Lagrangian (‖x'‖²−‖hx‖²)/2 gives that second-order equation, with x'(0)=Kx(0) required to select the original flow. Its doubled initial-value freedom would otherwise enlarge the dynamics.

The conserved stationary projection is present already in the preparation. Local relaxation exposes it through phase mixing of the continuous spectrum. These calculations do not supply a law that writes a new exclusive detector value, derive physical time or a relativistic action, or establish that increasing-width or rootless Omega realizes this chosen binary sum.
