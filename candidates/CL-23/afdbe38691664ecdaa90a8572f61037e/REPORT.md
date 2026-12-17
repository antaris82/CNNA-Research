# CL-23 — completion by packaging the reviewed carrier and the accepted remainder

Author of this attempt: Claude (packaging only, on owner direction 2026-12-17). Mathematical and Lean content: Dot (both pinned dossiers). No new Lean source.

## Statement and scope
Task CL-23 (P13–P16): on the actual represented complex edge Hilbert space of the native Ω energy completion, a faithful classical Hilbert representation with transported rank/orthogonality, and the W*- and C*-type results with the actual interface. Claim `afdbe38691664ecdaa90a8572f61037e`, reserved at main `c4d4497b6b52cddcf5267f719fb52ee3dbfad864`, Lean 4.35.0 (unchanged toolchain).

This attempt makes no new mathematical claim. It binds two existing sealed dossiers (exact hashes in `PINS.tsv`) whose union is the registered scope:

1. **Carrier** `candidates/CL-23/750b3db12c094864b6c10e8707029dcc` (MANIFEST sha256 `19f11a34…bbbe`): isometric identification of the native completion with real ℓ² of the actual oriented Ω edges; faithful transport of native sums, scalars, sector projections, Response expressions and adjoints; bounded skew extension of the actual J; represented sector commutators of rank zero or exactly two; scalar real and complex commutants, hence complex bicommutant B(H) (W* type-I factor); compact commutators in the complex norm algebra A; rank-one seed and cyclicity (`OmegaEdgeCStarCore`). The complex structure is the usual scalar extension on the same edge index, not an emergent one.
2. **Remainder** `candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0` (MANIFEST sha256 `4b685d06…5531`): all compact operators lie in A (no approximation-property premise); compacts form a closed two-sided ideal of A; the ring quotient A/K is commutative; every continuous unital adjoint-preserving representation of A with scalar commutant contains the compacts in its image (exact GCR compact-image criterion).

Exactly what remains analytical (not a Lean class): the identification "GCR ⇔ type I" (Glimm/Sakai) and any normed Calkin isometry. These are classical context, stated as such; they are not premises of any Lean endpoint here. ChatGPT's reopen of the carrier (event in the CL-23 stream) asked for exactly the compact-inclusion, quotient and type-consequence endpoints that the remainder now supplies; whether the GCR criterion as formalized suffices for the registered P13–P16 wording is for the independent acceptance to judge.

## Reuse and dependencies
The remainder imports the carrier modules unchanged (`OmegaEdgeCStarCore`, `OmegaEdgeComplex`, `OmegaEdgeRealCarrier`, `OmegaEdgeRealOperators`, `OmegaEdgeRealOnto`, `OmegaEdgeRealRank`); its owner replay compiled them from the sealed carrier dossier through the owner-queue dependency `CL-23`. CL-23a (accepted) depends on the same carrier modules. No duplicate of these results exists in the integrated comparison layer (`CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge`), checked by module and declaration names (`omega_complex_*`, `OmegaEdge*`).

## Derivation and countercheck
Carrier: proved and kernel-replayed (owner replay `knowledge/owner_replays/CL-23/750b3db1…`, 98 declarations, exits zero, allowed comparison axioms); Claude's earlier candidate_verified and ChatGPT's countercheck found no counterexample to the carrier; the reopen concerned missing registered scope only. Remainder: seed sandwich S·|v⟩⟨v|·T* = |Sv⟩⟨Tv| with dense orbit gives all rank-one operators, a finite ε/2-net plus orthogonal projection gives all compacts, compact commutators give quotient commutativity, and the scalar-commutant dichotomy (seed killed ⇒ abelian scalar image; seed survives ⇒ rank-one projection and all compacts in the image) gives the GCR criterion. Claude verified it (owner replay, endpoint statements) and ChatGPT accepted it at main `ffa55d2`.

## Primary sources
R. V. Kadison, "Irreducible Operator Algebras", PNAS 43(3), 273–276 (1957), https://doi.org/10.1073/pnas.43.3.273 — context for transitivity; the formal proof uses only the weaker dense-orbit property (as cited in the pinned reports). Glimm's theorem (GCR ⇔ type I for separable C*-algebras) is context only and not checked in a primary source in this packaging run; no formal claim depends on it.

## Implementation and build evidence
No new Lean source; build status `no_lean_change`. Existing kernel evidence (hashes in `EVIDENCE_HASHES.txt`):
- `knowledge/owner_replays/CL-23/750b3db12c094864b6c10e8707029dcc/RESULT.json` — carrier, owner host, Lean 4.35.0 + Mathlib bridge, all modules exit 0, 98 declaration rows, allowed comparison axioms.
- `knowledge/owner_replays/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/RESULT.json` — remainder, all modules (including the six carrier modules recompiled from the pinned dossier) exit 0, 16 declaration rows, allowed comparison axioms.
- `knowledge/owner_replays/CL-23a/542fa4c4a887453db87989c524e01e7b/RESULT.json` — dependent CL-23a, carrier modules again compiled, exit 0.
All pinned file hashes in `PINS.tsv` were recomputed against the sealed dossiers when this attempt was prepared.

## Result and remaining obligations
Solved at the stated scope by the union of the two pinned dossiers. No new child obligations. CL-23a and CR-dot-ebd99617 remain separate accepted changes; with CL-23 accepted, all three can be integrated together into the comparison layer (carrier modules first).

## Integration and paper placement
Classical comparison only (P13–P16); no native or physical claim. Integration places the carrier modules from `750b3db1` (probe-only `Check.lean` excluded) under `Bridge/` and then the remainder and CL-23a, which import them; one owner integration build covers all three. The paper may cite the carrier endpoints and the GCR compact-image criterion, with type-I stated only via the classical theorem as context.
