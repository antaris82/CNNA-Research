## Statement and scope

CL-38 / P36, native base `104f88f7f8ff4e7f1d567340334e8033dce82c38`. For the generated triangle of unit vectors on the named CNNA paired Response carrier, the Bargmann coordinate in the existing orientation is $(1+i)/4$. The ordered loop of line projections has energy $1/8$ on the first unit vector. The positively scaled factorization has amplitude $d=\sqrt{1/2}/2>0$ and the unit phase $(\sqrt{1/2},\sqrt{1/2})$, uniquely specified by that factorization at the certified apart amplitude.

## Reuse and dependencies

The one import is `Phase3_0063.GeneratedTriangle` (source SHA-256 `e612795bf4b2d9d2f32f94c8e53e109e870cadd60c0886289c5ac331372fb1a7`). Reuses `p3bm_triangle_expr_eval` to certify generation from the actual source mode, `p3bl_frame_triangle` for the cyclic invariant, `p3bl_line_loop_read` and `p3bl_line_loop_energy` for the two different readouts. `p3bl_unit_triangle_exists` gives the earlier nonreal unit witness but does not package its exact coefficient, loop energy and normalized phase. Uses the existing constructive native `r84C_sqrtR_square` and apart cancellation law; no new model, number carrier or unconstrained real inverse.

## Derivation and countercheck

Take $a=u_0$, $b=r(u_0+u_2)$, $c=r(u_0+u_3)$, $r=\sqrt{1/2}$. Orthogonality gives each unit energy. The existing frame triangle gives $(r^4,r^4)=(1/4,1/4)$. Acting by the ordered projections on $a$ yields the same complex coefficient, but its squared magnitude is $1/16+1/16=1/8$. The phase coordinate $(r,r)$ is unit; multiplying it by the positive real $d=r/2$ gives the invariant, and the same $d$ is proved to be the native nonnegative square root of the loop energy. Cancellation uses a proof of apartness $0<d$, not an excluded-middle test on a real. This is not a unitary loop: its energy is $1/8$, so replacing it by its unit phase would erase the actual attenuation. The coordinate orientation remains the existing ordered triangle's.

## Primary sources

E. M. Rabei, Arvind, N. Mukunda, R. Simon, *Bargmann invariants and geometric phases: A generalized connection*, Phys. Rev. A 60, 3397 (1999), [DOI 10.1103/PhysRevA.60.3397](https://doi.org/10.1103/PhysRevA.60.3397). Checked [author preprint §II, equations (2.8)–(2.9)](https://arxiv.org/pdf/quant-ph/9907080#page=6): cyclic product, trace of the ordered projectors, and the negative-argument convention for the free-geodesic polygon. This is precedent for the invariant and its phase, not a proof of the actual CNNA witness. We calculate the algebraic phase of the ordered product and do not identify it with a continuous geodesic phase, physical time evolution, or a primitive-reflection synthesis.

## Implementation and build evidence

`UnitTrianglePhase.lean` packages the actual 0063 witness. Lean 4.35.0; `lake build +Phase3_0063.GeneratedTriangle` (1,001 dependency jobs) and isolated `lake env lean` exit zero. The unfiltered build output is in `build.log`, and the 11 new laws and accompanying definitions are probed in `axioms.log`. No Mathlib, new Lean axioms, classical choice, full build or `lake check`.

## Result and remaining obligations

The exact coefficient, loop energy and normalized phase are proved in isolation. Independent review and integration are outside this attempt; no new blocking child is required. Primitive-word realization of each line projection and a continuous geometric-phase identification are not asserted.

## Integration and paper placement

Part C (operator algebra and line loops). Attach in or next to `Phase3_0063.GeneratedTriangle` and record the precise result and assumptions at P36. No change to the original triangle or transport convention is needed.
