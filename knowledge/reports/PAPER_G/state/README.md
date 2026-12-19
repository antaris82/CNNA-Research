# A state with exact regional vector representatives and no global vector

Paper G, algebraic state and quantization comparison. Native research draft against `787a63622f4aa3d77fc100022eed3864adac1792`. This isolated result awaits adoption, independent review and integration.

## Construction

Fix any base point $p$ of the rootless tree. Work in the existing real algebra $A_p$ of finite response expressions modulo equality of action on the named energy completion. The scalar ring is $K=\mathrm{TreeR}\,\mathrm{QStar}$. The operations, unit, star, cone regions and vector states are those of G685, G691–692, G705 and G714. In particular a finite expression can act on an infinite carrier.

The old function `p3cwOutsideScalar` in Phase3_0099.RegionalScalar sends each sector generator to zero and the unit to one. Its recursion is multiplicative. Does it survive taking the quotient by equality of operators?

* Every finite expression fits under one anchor by directedness (`g_escape_envelope`). For two expressions use the envelope of their sum. The unit vector on the edge entering this anchor is killed by the cone projection by G706. Thus its vector state evaluates both expressions as their outside scalars. Equality of action forces equality of these scalars (`g_escape_respects_eval`).
* This defines the unital, linear, multiplicative and star-preserving functional $W_p$ on the actual quotient. The identity $W_p(x^* y)=W_p(x)W_p(y)$ proves positivity and factorization. It is unchanged by rebasing and by $x\mapsto t^*xt$ for every algebra element satisfying $t^*t=1$, in particular every G716 paired-reflection history.
* On each cone the entering edge realizes the entire restricted functional. These restrictions determine $W_p$ uniquely. Given any finite list of elements there is an anchor such that the entering edge of **every** dominating anchor yields exactly all prescribed values. This is eventual equality for each finite list.
* No single vector realizes the global functional (`g_escape_no_vector`). Equality on all $P_a^*P_a$ forces every projected component of that vector to vanish by G714. G718 then forces the vector to vanish, contradicting the unit value. The statement even excludes unnormalized vectors.

The quotient by zero Gram distance is explicitly identified with $K$ by mutually inverse maps. The cyclic left action becomes multiplication by $W_p(x)$. Every sector projection acts as zero there although the actual operator fixes a named unit vector (`g_escape_invisible_sector`, `g_escape_nonfaithful`). This computes the algebraic cyclic quotient over the intrinsic scalars. No complex Hilbert completion is used.

## Tests of canonical relations

Applying the character gives three precise obstructions on the **global** algebra.

1. $xy=yx+s1$ implies $s=0$. The commutator has expectation zero on a cofinal tail of the actual unit probes, whose unit expectation stays one. This tests each fixed pair. It does not interchange the probe limit with an operator limit.
2. $xy=s\,yx$ for two isometries implies $s=1$. The native multiplier here is real. This excludes the sign twist for the specified global isometries.
3. $x^2=0$ and $xx^*+x^*x=s1$ imply $s=0$.

For a positive control choose distinct mode indices $i,j$ and the real matrix unit $a=E_{ij}$ from `p3jbMatrixUnit`. Genuinely on the same algebra, the element $q=E_{ii}+E_{jj}$ satisfies

$$
a^2=0,\qquad aa^*+a^*a=q,\qquad q^*=q^2=q,\qquad qa=aq=a\ne0,\qquad q\ne1.
$$

On the actual defect vectors $u_i,u_j$, the lowering map sends $u_i$ to zero and $u_j$ to $u_i$, and its adjoint reverses that transition. Thus the real one-mode fermionic relations hold with the corner unit. The global character vanishes on all these matrix units. The change of unit explains precisely why the positive control escapes the global obstruction. See `g_mode_car`, `g_mode_vacuum_pair`, `g_escape_mode_zero`.

No physical Hamiltonian, ground-state choice, particle interpretation, many-mode CAR, complex Weyl relations, or spacetime locality follows here. This leaves limits, unbounded generators, alternative representations and larger algebras open.

## Relation to previous work

G706 supplies omitted-edge vectors, G718 supplies totality and P112 concerns a pair of regional vector states under transport. The O6 vacuum drafts use specified arm windows or outlet dynamics. CL-23a uses an ultrafilter on the complex operator realization. None of these inputs asserts the quotient and global-versus-corner test above. The relationship to the CL-23a state is especially narrow. On each fixed finite expression its ultrafilter eventually kills each of the finitely many sector generators on the edge probe. Structural induction therefore gives the same scalar pattern after realization. This comparison observation has not been kernel-checked here. No new Mathlib result is asserted.

## Replay

Compile `EscapeCharacterDraft.lean` outside the registered libraries against a built native tree with the pinned Lean 4.35.0. Use the existing joint probe from `knowledge/reports/EF_WORKFLOW_2026-12-19/joint/check.lean.txt` after importing Lean and the draft in a separate temporary environment.

The isolated run reused native objects from a local checkout at `b17b9d542c35fbc89c035da53dc1caa162f574a0`. The 949 reachable project source modules matched the base byte for byte and corresponding compiled objects were present. This is a source comparison of cached dependencies, with no clean rebuild of the dependencies. All 40 theorem and nine definition axiom reports passed. The full isolated census included 117 constants. Of these, 63 use no axioms, one uses only `Quot.sound` and 53 use `propext` and `Quot.sound`. The draft imports only existing native modules. No production audit or release is included.
