## Statement and scope

CL-26 / P24. For every native `TField K` (which includes characteristic zero), the existing `LocalStar.Zorn.p3epDouble` from two `Quat.H4 K` coordinates to `Z8 K` has the explicit two-sided inverse `p3epUndouble`. The inverse preserves addition and scalar multiplication using the existing coordinate operations; it transports the product and signed norm on all Zorn coordinates. Native base commit: `9f713048a27a12711e32a2b81ec3fd1fa4ecf50a`; toolchain Lean 4.35.0.

## Reuse and dependencies

Single import `Phase3_0137.ZornQuaternion`; its file SHA-256 is `914479eb5ff1e70e50cb4f57d432b7e6dab1add380db70977d5ea9a512aa5f39`. The norm and product endpoints apply `p3ep_double_norm` and `p3ep_double_mul`, not a second polynomial certificate. Coordinate equality uses `Quat.h4_ext` and `z8_ext`. Operations are `addG`/`smulG`, `Quat.addH`/`Quat.smulH`. Source search for the specific forward map, inverse and product/norm endpoints found the forward map and identities in 0137, not a native inverse for this map.

## Derivation and countercheck

Writing a Zorn coordinate as $z=(a,x,\ell,d)$, the scalar coordinates of the two recovered quaternions are $(a+d)/2$ and $(a-d)/2$. Their vector coordinates are $(\ell-x)/2$ and $(\ell+x)/2$, respectively. The two diagonal formulas and the three signed vector pairs reduce to sums and differences of $u+v,u-v$. Right and left identities are checked separately; no dimension argument or choice of preimage is used. At $x=e_1,\ell=0$ the two vector entries are $-e_1/2,+e_1/2$; reversing these signs would fail the arbitrary-coordinate round trip. If 2 were zero the sum/difference block would collapse and the inverse argument would fail; the native field supplies nonvanishing via `natCast_succ_ne_zero`. This is not a classification in characteristic two.

## Primary sources

Pilar Benito, Cristina Draper and Alberto Elduque, *Models of the octonions and G₂*, Linear Algebra Appl. 371 (2003), 333–359, DOI [10.1016/S0024-3795(03)00478-6](https://doi.org/10.1016/S0024-3795(03)00478-6). Read the [reproduced original text](https://www.academia.edu/26179917/Models_of_the_octonions_and_G2), introduction p. 334 (Zorn vector matrices and quaternion doubling) and Section 2, Theorem 2.1 and its proof (different quaternion model using End of a two-dimensional space, assuming characteristic not 2). The structural link is known. The candidate inverts CNNA's particular signed coordinate convention against its native operations; it neither proves equivalence to the paper's specific End model nor asserts new octonion theory.

## Implementation and build evidence

`DoubleInverse.lean` introduces one map and six public laws: `p3ep_undouble_double`, `p3ep_double_undouble`, `p3ep_undouble_add`, `p3ep_undouble_smul`, `p3ep_undouble_norm`, and `p3ep_undouble_mul`, all in `LocalStar.Zorn`. The exact reserved Git tree was verified before the isolated target build. `lake build +Phase3_0137.ZornQuaternion` (50 jobs) and `lake env lean <candidate>` both exited zero. `axioms.log` is from the same source with one `#print axioms` per public endpoint appended and checked by `lake env lean`. The dependency's own existing evidence is retained in the raw build log. No full build or production edit.

## Result and remaining obligations

The exact native inverse and its linearity/product/norm laws are proved in isolation. No linked additional obligation is required by this result. Independent review and subsequent integration remain open; no new Response dynamics or carrier equivalence beyond this coordinate map is claimed.

## Integration and paper placement

Attach beside the signed doubling in `Phase3_0137.ZornQuaternion` or as a thin dependent native module; in either case use the existing import closure. Extend P24 after review and bind its final FQNs and fresh evidence. Fits Part C (algebra): a previously one-way coordinate description becomes reconstructive; no continuum or physical interpretation is used.
