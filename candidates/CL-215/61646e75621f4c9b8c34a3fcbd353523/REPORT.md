## Statement and scope

CL-215; claim 61646e75621f4c9b8c34a3fcbd353523; source baseline c2c9db03d0193e9488874eb414ea08baaa8dec94; isolated replay on its event-only child 91516a4708c6d42569740e273f61814bccf3ae2a. For every named input consider one prescribed update on each actual regional image. A single global map realizing these updates requires absorption consistency at every nested pair of anchors and is unique if it exists. With named output representatives and a cofinal modulus it exists precisely under this compatibility. The candidate proves that the scalar energy increments on the cofinal output track are exactly its squared energy distances. It constructs the needed modulus directly from the named input on the actual outward-spine schedule when regional updates preserve the projected input energy. Thus for that energy-preserving class, with named outputs, compatibility suffices without an independently supplied output-tail modulus. No map of a physical clock is assumed or inferred.

## Reuse and dependencies

ProjectiveDynamicsDraft.lean is a byte-for-byte adoption of the unsealed source by ChatGPT in knowledge/reports/PAPER_H/local_global at the pinned baseline (SHA-256 0b3773a1805f842237d3c46bc15d96f9b3949779b069a39a122b16e265db6225). It is included unchanged solely so ScalarTrack.lean can replay its exact declarations in isolation. ScalarTrack.lean is the new addition. Reuse ConsolidatedR78.BishopProjectiveClosure, G555 projection Pythagoras and G707 best approximation. Phase3_0130.ArityCofinality supplies the actual schedule p3dotOut, its monotonicity and a propositional per-tolerance energy-witness theorem. That existential theorem is not a function returning an index; outIndex and namedScheduleModulus give such functions explicitly. G0j53 supplies finite-edge convergence of the named limit, used to retain the actual input modulus. CL-216 prescribes full vectors on a dense core, and CL-209 tests incompatible specified rotations; both are different from these coherent projected laws.

## Derivation and countercheck

At ordered stages i≤j, the projection of output j to stage i is output i. Pythagoras therefore makes their squared difference exactly E(output j)−E(output i). Constructive comparison of unary paths converts an ordered scalar tail bound to the full two-index vector bound without selecting a sign for completed reals. A scalar upper cap suffices only with a certified rate of approach, not from boundedness alone.

At precision k take the finite named stage selected by the input modulus. outIndex computes an enclosing actual anchor from the stage root, the largest path label bound and the spine coordinate. Finite-edge passage to the named limit bounds the error of this stage by the original Cauchy tolerance; the projection's best-approximation property transfers that bound to every later stage. Local preservation of projected input energy transfers the scalar tail to the outputs. The resulting global map also preserves energy. More generally, if all regional maps are nonexpansive on their projected inputs, any realization is nonexpansive on the full carrier. For arbitrary local laws that do not preserve projected input energy, the scalar tail is still a hypothesis.

The adopted common_tick theorem compares actual integer tick counts through multiplication of unary paths. It is necessary under a shared step; it does not select tick lengths. The adopted composition and identity equivalences check each projected input and use separation of global vectors by the regional measurements. These statements do not make a local projection invertible, nor do they cure the incompatible quarter-turn data of CL-209.

## Primary sources

Project Paper H, PROJECTIVE.md, pinned baseline: https://github.com/antaris82/CNNA-Research/blob/c2c9db03d0193e9488874eb414ea08baaa8dec94/knowledge/reports/PAPER_H/local_global/PROJECTIVE.md ; actual named completion in R78 and G548. E. Specker, Nicht konstruktiv beweisbare Sätze der Analysis, J. Symbolic Logic 14 (1949), 145–158, DOI 10.2307/2267043, introduction, https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/nicht-konstruktiv-beweisbare-satze-der-analysis/7DF80F87A63EAA248758D8C27416CED1 : the supplied-modulus problem for bounded monotone rational sequences motivates retaining the scalar rate. This general comparison is not a CNNA impossibility theorem and is not imported by the proof.

## Implementation and build evidence

Both Lean files are unregistered. Lean 4.35.0; isolated targeted dependency build from the exact reservation with a reused local native cache (925 jobs); adopted file compiled to an isolated temporary .olean only, then ScalarTrack.lean and a temporary endpoint probe both exited 0 without warnings. The logs show 18 new and 15 adopted proof or construction endpoints. outIndex_encloses has no axioms; all others are within propext and Quot.sound. No native_decide, sorry, admit, Classical or new axiom. No full project build or independent review is asserted.

## Result and remaining obligations

Resolved at candidate level within the registered conditional scope: necessity and uniqueness, construction with named data, schedule independence, finite composition and common tick checks. New effective modulus and positive reconstruction in the energy-preserving subclass. For arbitrary laws no automatic scalar rate; neither a realized physical dynamics nor a common Lorentz time follows. Those questions are already separated in CL-209, CL-216 and CL-217–220; no duplicate follow-up created.

## Integration and paper placement

Paper H, local/global supplement, projected laws. Independently replay the original source unchanged and the ScalarTrack extension; place the latter beside the projective construction if accepted. No active module, Lake registration or canonical catalogue table was changed.
