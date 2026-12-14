# CL-83 / P54 — Distance from the target range after one crossing

## Statement and scope

For the actual crossed R249 base/deep pair, let x have unit energy and be initially dark in the target projection P. Reflect once in the other cut, possibly with words of actual primitive reflections before and after the crossing, every letter of either word commuting with P. For every unit-energy y fixed by P, the real-valued evaluation of the native energy distance from the output to y is at least sqrt(2−4 sqrt(2)/3). Both directions are separate endpoints; empty prefix and suffix give the bare crossing. The evaluation is the square root of the native energy of the native difference, not a replacement model or a new Hilbert-carrier assumption. Reserved source: ac6fdba03eb7262ffc4e263deece636770e934a2, Lean 4.35.0.

## Reuse and dependencies

Phase3_0153.CrossingResidual is the integrated CL-48 source; reuse cl48_dark_deep_retained_upper and cl48_dark_base_retained_upper. FoilPrimitiveFeederBoundary supplies ff_foil_primitive_word_commutes and the exact per-cut commutation predicate. Compose the native reflection energy isometry over the existing p3psWord evaluator. The native pairing symmetry, difference identities, self-adjoint projection and r61C_haarPair_cauchySchwarz provide the overlap bound. Bridge.RealEvaluation evaluates native scalars with exact real_le, real_mul, real_add, real_neg and real_ofQ. Mathlib supplies only the real square-root comparison. The retained-energy and pure-transfer statements in CL-48 do not state a distance to every unit target vector.

## Derivation and countercheck

For the output z and target y, self-adjointness gives ⟨z,y⟩=⟨Pz,y⟩. Cauchy–Schwarz bounds the square of this overlap by E(Pz)E(y)≤8/9, so the real overlap is at most 2 sqrt(2)/3. By symmetry and the difference laws, E(z−y)=2−2⟨z,y⟩. Apply monotonicity of the real square root. The commuting prefix preserves darkness and energy; the commuting suffix preserves the projected energy along with the total energy. The bound is strictly positive because 2<9/4. The abstract retention estimate is sharp in a two-dimensional Euclidean model with P projecting to the first coordinate, z=(sqrt(8/9),1/3), and y=(1,0); attainment for the actual R249 family is not required or asserted.

## Primary sources

P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, DOI 10.1090/S0002-9947-1969-0251519-5, Theorem 2, pp. 384–385 (original from the AMS journal). Its projection block involving CS is the classical comparator for the crossed-cut retention model in CL-48; the cap and the distance statement here are derived from CNNA endpoints, not assumed from Halmos's theorem.

## Implementation and build evidence

OneCrossingDistance.lean is isolated. The first call preceded production of the integrated CrossingResidual object and returned an import-not-built error. The targeted source build completed 2648 jobs; isolated replay exited zero with no candidate warnings. All three public statements were separately axiom-probed. Exact commands and outputs are in build.log and axioms.log.

## Result and remaining obligations

The target claim is the distance bound in both crossed directions with the commuting context. No claim concerns arbitrary noncommuting words, more than one crossing, or attainment of the bound by actual R249 data. No newly required child was identified.

## Integration and paper placement

Part D2 / P54, downstream of CL-48, in the classical bridge only. Keep the native source and all canonical records unchanged until independent validation and integration.
