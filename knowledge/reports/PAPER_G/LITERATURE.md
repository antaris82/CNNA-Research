# Paper G · External definitions and scope of the comparisons

Sources checked on 19 December 2026. Section and equation numbers refer to the linked versions. The equations below specify what each comparison tests. The external results have their own hypotheses. No external theorem is a dependency of the native Lean proofs.

## Scope of the survey

* M. Dedushenko, [*Snowmass White Paper: The Quest to Define QFT*](https://arxiv.org/pdf/2203.08053), §§1–3, especially §3, printed pp. 10–12. Sections 2.1–2.4 organize the discussion around correlators, algebraic approaches, functorial field theory and conformal field theory. Section 3 describes coverage gaps involving gauge theories, noncompact slices, defects and theories without Lorentz symmetry. The conclusion concerns the breadth of existing definitions at the time of the survey. A universal impossibility claim would require a separate proof. A failed relativistic test limits the particular relativistic interpretation.
* H. G. Dosch and V. F. Müller, [*The facets of relativistic quantum field theory*](https://doi.org/10.1140/epjh/e2011-10030-6), 2011, [authors’ version](https://www.thphys.uni-heidelberg.de/~dosch/facets-preprint.pdf), §§0.2.3 and 0.3.1–0.3.5, pp. 9–21. Compare the role of fields and particles as well as the separate aims of general, algebraic, constructive, perturbative and lattice methods. G uses these methods as overlapping points of comparison. It makes no ranking of physical models.

## Regional algebras and spacetime

R. Haag and D. Kastler, [*An Algebraic Approach to Quantum Field Theory*](https://doi.org/10.1063/1.1704187), *J. Math. Phys.* **5** (1964), p. 849, requirements (1)–(5). Their indexing sets are open regions with compact closure in Minkowski spacetime. The algebras are C*-algebras. Inclusion implies algebra inclusion, complete spacelike separation implies commutation, and the inhomogeneous Lorentz group acts covariantly. They discuss both common-unit and nonunital conventions.

R. Brunetti, K. Fredenhagen and R. Verch, [*The generally covariant locality principle*](https://arxiv.org/pdf/math-ph/0112041), Definition 2.1 and Proposition 2.3(a)–(d), pp. 7 and 10–11. The spacetime embeddings and their induced algebra maps enter the definition. Causality and the time-slice axiom are additional conditions. An order-preserving assignment to cones tests one implication. Its converse would recover order from inclusion under the specific CNNA assumptions. The identification of disjoint edge sets with spacelike separation still needs its own geometric map. Commuting overlapping algebras alone would be consistent with the direction of the original locality implication.

## Reflected time and Euclidean reconstruction

K. Osterwalder and R. Schrader, [*Axioms for Euclidean Green’s Functions*](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-31/issue-2/Axioms-for-Euclidean-Greens-functions/cmp/1103858969.pdf), *Commun. Math. Phys.* **31** (1973), p. 88, E2. The positivity test involves a sequence of distributions evaluated against reflected test functions and positive-time test functions. Their [1975 correction](https://doi.org/10.1007/BF01608978), §IV.1, p. 287, Eqs. (4.1)–(4.2) and the [reconstruction theorem](https://scispace.com/pdf/axioms-for-euclidean-green-s-functions-ii-with-an-appendix-4g1guiqrrx.pdf#page=7), uses E0′ or E0″ in addition to E1–E4 as sufficient hypotheses. This does not establish a general necessity claim for linear growth. See also Dedushenko §2.1 on the growth hypothesis. G makes no reconstruction claim.

P. Jorgensen, K.-H. Neeb and G. Ólafsson, [*Reflection positivity on real intervals*](https://arxiv.org/pdf/1608.04010v2), Definition 2.6, p. 4. Specialize the group to the integers and the involution to sign reversal. One requires positivity of both the ordinary difference kernel on the group and the reflected sum kernel on the chosen positive subset. For real samples the latter test is

$$
\sum_{i,j} c_i c_j K(n_i+n_j)\geq 0.
$$

A finite negative witness with all indices strictly positive also rules out any extension preserving those samples and that reflection. For $K(n)=a^n$ the displayed form equals $(\sum_i c_i a^{n_i})^2$. This identity alone leaves the difference kernel and the extension to continuous times open. For example, if $a<0$, a continuous-time reflected sum kernel matching $K(1)$ would violate the diagonal test at $1/2$. The negative example lies outside CL-104, where `coefficient_nonnegative` proves $a\geq0$. Applying the test directly to real-time oscillations does not implement analytic continuation.

## A common domain for the oscillator

J. Dereziński, [*Introduction to Representations of the Canonical Commutation and Anticommutation Relations*](https://arxiv.org/pdf/math-ph/0511030v2), §5.7, Theorem 17, p. 22, and Theorem 21, Eq. (40), p. 25. The first comparison uses creation and annihilation on the finite-particle domain. With a one-particle vector of squared norm $r$, the bosonic commutator there is $rI$. The CNNA test uses its own real scalar system, a chosen arm, weights and a common domain for both compositions. The comparison with a complex regular Weyl representation would additionally require a compatible complex Hilbert realization, control of the unbounded field operators and the exponentiated relations. The scale $r$ has no physical calibration here.

## Characters, states and the vacuum

S. Waldmann, [*States and representations in deformation quantization*](https://arxiv.org/pdf/math/0408217), §6.2, Eqs. (6.7)–(6.13), Definition 6.6 and Theorem 6.7, pp. 21–22, gives the algebraic GNS construction. For a unital scalar *-character $\chi$ over the complex numbers, $\chi(x^* y)=\overline{\chi(x)}\chi(y)$. The null space is its kernel, and evaluation identifies the resulting quotient with one scalar dimension. This follows directly by factoring the Gram form and using $\chi(1)=1$. The native real version uses the trivial scalar involution. Extension to a specified complex completion and equality with a separately constructed state require explicit maps. A cyclic vector in a quotient gives no automatic vector representative on the original carrier. The relativistic vacuum test further requires the translation spectrum and covariance in Dedushenko §2.1.

## Thermal weights and the critical boundary

R. Haag, N. M. Hugenholtz and M. Winnink, [*On the Equilibrium States in Quantum Statistical Mechanics*](https://denebola.if.usp.br/~jbarata/leituras-recomendadas/HaagHugenholtzWinnink.pdf), *Commun. Math. Phys.* **5** (1967), §III, pp. 225–226, Eqs. (3.27)–(3.32). In their ordering the lower boundary value is $\omega(B\alpha_t(A))$ and the upper boundary value is $\omega(\alpha_t(A)B)$. The strip and its boundary relation refer to a specified time evolution and state.

A. an Huef, M. Laca, I. Raeburn and A. Sims, [*KMS states on the C*-algebras of finite graphs*](https://arxiv.org/pdf/1205.2194), Eq. (1.3), Theorems 3.1 and 4.3. For one vertex with $q\geq2$ loops, the adjacency spectral radius is $q$. Under the paper’s gauge dynamics, setting $r=e^{-\beta}$ yields the geometric convergence test $qr<1$. A fixed positive multiplicity factor in the CNNA shell count leaves that threshold unchanged. At $\beta=\log q$ the graph system has a KMS state factoring through the graph algebra even though the geometric series diverges. This example separates a failure of trace normalization from exclusion of every equilibrium state. The identification $r=e^{-\beta}$ here belongs to the external unit-gap dynamics. A temperature interpretation of the native ratio needs a physical clock, an energy scale and a state on the chosen algebra.

## Time ordering and factorization

K. Fredenhagen and K. Rejzner, [*Perturbative algebraic quantum field theory*](https://arxiv.org/pdf/1208.1428), §§5–7, treat deformation quantization of free fields, interacting time-ordered products and renormalization. These are separate tests for a proposed dynamic extension of a static Green operator. Compare the condition on causally ordered supports and the extension problem at coinciding points.

K. Costello and O. Gwilliam, [*Factorization algebra*](https://arxiv.org/pdf/2310.06137), Definitions 2–3 and Remark 1, pp. 10–11. Their underived comparison requires an isomorphism from a tensor product to the value on a disjoint union and a cosheaf condition for Weiss covers. The derived version has its own descent requirement. Section 2 of G tests the first requirement only for the proposed multiplication map over a field. It supplies no identification of tree cones with manifold opens.
