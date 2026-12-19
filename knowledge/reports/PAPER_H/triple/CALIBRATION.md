# Can admitting one more child set the number of cycles?

The geometric input is an exact change of the visible sector on the two internal edge units. The dynamical proposal below **matches the squared displacement to that squared change**. This matching postulate is additional. The integer counts are outputs of the test. There is no supplied target phase, duration, count exponent or coefficient. This gives a common limiting time for several specified implementations, conditional on their block structure.

## One increment of the view

Let $P_{a,q}$ denote the sector projection of actual width $q$ at $a$, $\rho_q=1-1/q$. For an admitted outgoing unit edge $g$,
$$
 d_q^2=\|(P_{a,q+1}-P_{a,q})g\|^2
       =\rho_{q+1}^2-\rho_q^2
       =\frac{2q^2-1}{q^2(q+1)^2}.
$$
Indeed the projection ranges are nested and the diagonal read is $\rho_q^2$. [VisibleTickDraft.lean](VisibleTickDraft.lean) proves the exact difference for any two nested widths, orthogonality of successive increments, energy addition and the two-edge formula. The two measurements use the source of each edge separately and add their squared norms. We do not add the two projected vectors before squaring. For internal coordinates $(a,b)$ the resulting budget is $(a^2+b^2)d_q^2$. Throughout this test the reference view uses the same $q$ at each source, even if the operations in the current block use wider views.

Here $\sum_{q\ge Q} d_q^2=1-\rho_Q^2$ tends to zero, while $d_q=\sqrt2/q+O(q^{-2})$ has divergent sum. The successive **sector increments** are orthogonal. Their direct sum cannot by itself produce a continuing phase. The following dynamics keeps reusing the same two internal directions.

## A class of inputs to the test

Write $P$ for the orthogonal projection onto the two-dimensional span of the fixed edge units $e,f$ and $J e=f,\ Jf=-e$, zero on its complement. At each smallest width $q$ use a native orthogonal block $L_q$ with
$$
 \|(L_q-I)/\delta_q-J\|_{\rm op}\le \epsilon_q,\qquad
 \epsilon_q\to0,\quad\delta_q>0,\quad q\delta_q\to0 .
$$
Use a consistent orientation. Examples include the [14-letter program](MINIMAL.md) under its operator-norm criterion, the [28-letter program](ECHO.md) for all increasing triples and the [long positive program](STRICT_CHAIN.md) with the outer commutator reversed. The proof uses $\delta_q,\epsilon_q$ only for bounds. The controller never queries them. All three are choices of how to start and end a block.

### A common program on the whole carrier

Take the least positive $n_q$ satisfying
$$
 \tfrac12\big(\|(L_q^{n_q}-I)e\|^2+\|(L_q^{n_q}-I)f\|^2\big)\ \ge d_q^2 .
$$
This calibration uses the two unit responses, independently of the unknown input later propagated. It is invariant under orthogonal changes of the test basis on the plane. The unit counts can be compared exactly with rational arithmetic for the given finite blocks by the [radial representation](../coupling/CONNECTED.md). Termination is proved below for all sufficiently late widths. No general termination at small widths is assumed.

Put $u=n\delta_q$. For $u\le 2d_q$ and every unit $x$,
$$
 \|(L_q^n-I)x-uJx\|\le u\epsilon_q+2u^2 .
$$
Telescope the increments, using $\|L_q-I\|\le2\delta_q$ for late widths. The estimate follows by summing $j\|L_q-I\|^2$ over $j<n$. Hence the square root of the mean test lies between $u(1-\epsilon_q-2u)$ and $u(1+\epsilon_q+2u)$ by the direct sum norm. Every earlier integer below $d_q/(\delta_q(1+\epsilon_q+4d_q))$ misses. Rounding $d_q/(\delta_q(1-\epsilon_q-4d_q))$ up gives a hit within the tested interval for large $q$. Thus
$$
 n_q\delta_q=d_q\big(1+O(\epsilon_q+d_q+\delta_q/d_q)\big).
$$
No monotonicity of long powers is assumed. The counts grow differently on two examples of the same seven-letter motif.

| Widths | Step of the double motif | Selected number of double motifs |
|---|---:|---:|
| $q,q+1,q+2$ | $\sim16/q^3$ | $\sim\sqrt2\,q^2/16$ |
| $q,2q,4q$ | $\sim4/q^2$ | $\sim\sqrt2\,q/4$ |

The 28-letter program gives $\sqrt2\,q^3/64$ and $\sqrt2\,q/8$ as equivalent counts respectively. The long matched program requires order $q^7$ whole blocks. None of these exponents appears in the stopping test.

### One execution with a common clock

Execute the selected count at each successive width from $Q$ onwards. For $Q\le M\le N\le RQ$, with $R>1$ fixed and integer endpoints, let $U_{N,M}$ be the actual interval product from width $M$ through $N-1$. Then
$$
 \sup_{M,N}\left\|U_{N,M}-
 \exp\big(\sqrt2\log(N/M)\,J\big)\right\|_{\rm op}\ \longrightarrow 0
 \qquad(Q\to\infty).
$$
Indeed one stage differs from $\exp(d_qJ)$ by $O(d_q\epsilon_q+d_q^2+\delta_q)$ by the count estimate and exponential expansion. Sum the errors using isometry and $\sum_{M\le q<N}d_q=\sqrt2\log(N/M)+O(1/Q)$. The error is $O_R(Q^{-1}+\sup_{q\ge Q}(\epsilon_q+q\delta_q))$. The maximum change during an incomplete stage at **block boundaries** also tends to zero by the same increment bound. Single constituent letters can still jump.

The logarithm labels endpoints after execution. It provides an additive parameter on multiplicative width ratios. Only bounded ratios in the tail are asserted. This is one program per initial width and includes all its interval propagators. It uses no condition that a chosen observation time coincide with the end of one specially designed trial.

### A decision on the carried input alone

A separate controller can also use its actual unit input $x_q$ at entry to each width. Take the first $n\ge0$ with
$$
 \|(L_q^n-I)x_q\|^2\ge d_q^2\|P x_q\|^2,
 \qquad x_{q+1}=L_q^n x_q .
$$
The entry state is retained during the comparison. If $P x_Q=0$, the sequence stays there by the zero count. Otherwise write $p=\|P x_Q\|>0$ for the fixed starting preparation. As long as $\|P x_q\|\ge p/2$, the same argument applies since $\|Jx_q\|=\|Px_q\|$. In the two bounding denominators replace $\epsilon_q+4d_q$ by $2(\epsilon_q+4d_q)/p$. The resulting interval error is $o_{R,p}(1)$, including the first stage that might violate the bound. The ideal rotation preserves $p$, excluding that violation for sufficiently large $Q$. This proves the **same limiting trajectory for every fixed preparation**. Even the realized products for each fixed active input satisfy the interval estimate, with constants dependent on the input. The counts at finite width need not agree across inputs. There is no uniform control here as $p$ goes to zero.

For arbitrary completed real data, finding a first hit may require deciding equality. This analytical statement supplies no general native decision procedure. Retention of the input and comparison without disturbance are also separate physical assumptions. The two unit calibration avoids both comparison with an unknown preparation and state dependence of the executed word.

## What the rule chooses and what it leaves open

The limit is invariant across these block implementations once the threshold and orientation are fixed. The same proof with a threshold $c^2 d_q^2$, $c>0$, gives $c\sqrt2\log(N/M)$. Replacing $d_q^2$ by $d_q^4$ in the unit test gives vanishing total motion for the examples above, since a hit has $n_q\delta_q=O(d_q^2+\delta_q)$ by the same linear bound and rounding. Thus equal energies on the two sides of the comparison are a substantive hypothesis. Reversing the word changes the direction. No derivation of that equality or of the word from Ω incidence alone is claimed.

The limit is a real rotation on one two-edge plane and identity elsewhere. On complexification the self-adjoint operator $i\sqrt2 J$ has both signs on that plane. No positive spectral selection, Lorentz action, common clock on arbitrary overlaps, or classical limit follows. The [finite controls](calibrate.py) check first hits and accumulated phase in the examples separately from the proof.
