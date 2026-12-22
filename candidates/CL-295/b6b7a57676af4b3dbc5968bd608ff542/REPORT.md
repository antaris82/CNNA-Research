# CL-295: arbitrary-input finite domain and exact separated contact markers

## Statement and scope

CL-295, claim b6b7a57676af4b3dbc5968bd608ff542, claim base c163b19ec961b80afeab98e505a28a7b5fb44763, replay revision c388dead2132ed398d5bd8d01b2ebd7400654df4. Lean 4.35.0. Native finite control-product contact on the named completed Omega energy carrier, with explicit bounds on observation radius and time. The exact native obligation is supplied in its delimitation alternative: characterize the effect of a prescribed grid and preparation rather than claim an Omega-selected geometry or autonomous physical time. Arbitrary initial states and finite distinct contact centers are allowed. No tensor-factor, physical-space or continuum assumption.

## Reuse and dependencies

The unsealed ChatGPT study `knowledge/reports/PAPER_H/terminal_energy/ContactTreeN.lean` already fulfills the native address/counter conversion, reversible contact, energy balance, disjoint finite layers and exact control readout. It uses `TreeCellCoordinates`, `OmegaCellTreeN`, `SixArm` and existing QStar/TreeR Haar pairing and rotation laws. The older `Contact.lean` is comparison, not native support. The original contact bytes are pinned unchanged. New results do not duplicate CL-297's two-mode product reflection or CL-298/299's work/clock results. The present claim adds the actual tag transport law for all inputs and selected lists, explicit finite domain and stability under nested windows, exact timing from initial incoming amplitudes, prepared outgoing markers and a same-state counterexample to uniqueness of the grid. The support.tsv paths match the exact base and replay source.

## Derivation and countercheck

Proof authors: ChatGPT (native six-arm, original contact and residue-grid recurrence), Dot (new native domain, marker propagation/localization, arbitrary incoming-control timing, contact selection counterexample, rational checks). Claude's review of the draft is not proof authorship.

- TagTransport: the two tags at each center translate as a pair by one coarse site per three free native moves. At the predecessor/successor site they undergo the actual state-dependent unit rotor if that site is listed, otherwise the identity. For arbitrary states their pair norm equals the initial tag norm on the corresponding characteristic.
- TagDependence: equality of an initial tag and the finitely sampled incoming control products with matching grid membership along its characteristic suffices for exact equality, even when all other data differ. A zero input factor gives an identity contact.
- TagSeparation: by native cancellation, localized right and left marker norms translate to distinct sites at every nonzero step; two markers initially sharing a coarse site cannot both have nonzero norm at one later site within their observation trails.
- TagWindows: the explicit native bound absN(stride j) + 3*n + 2 <= w suffices for both trails and every preceding control read used in those trails.
- ContactSelection: an actual sum of three orthogonal Haar vectors has both incoming reads equal to one and its right tag initially (1,0). At the selected center it rotates to (0,1). Empty versus singleton grid gives unequal states after the same reversible free transport. Energy preservation alone therefore does not select the contact grid.
- TagFiniteAgreement: if two arbitrary states agree on all cell reads within radius w and two lists agree on contact membership there, the new tag reads coincide exactly under the explicit bound. For the same state and grid, any wider finite window gives identical tag outputs at that read. This controls arbitrary exterior data, not merely finite-support inputs.
- PreparedMarkers: an actual four-vector preparation gives right and left unit tag norms at one coarse site and zero at all others. For every allowed finite observation radius the right marker travels to a+n and the left to a-n, retaining norm one at those sites and zero elsewhere. No combined bound body follows.
- ArrivalTiming: for any coarse center j and native horizon n the actual two incoming Haar vectors at j-n and j+n have product one at the chosen time at j, zero at every other checked time at j, and zero at every other checked site at that time. A clock or time-indexed switch is not supplied to the iterated contact operation. This is a prepared arrival law, not a selection of j, n or physical time from Omega alone.

Exact rational comparison: independent finite-support recurrence, disjoint contact layers, norm preservation, inverse, order independence, arbitrary exterior perturbation, separated prepared marker support and timed incoming overlap. 62,022 exact predicates. These tests compare the coefficient recurrence; Lean verifies the corresponding statements on the named carrier. See checks.py and check.log.

## Primary sources

Pinned repository primary definitions: ContactTreeN.md and ContactTreeN.lean, original Contact.lean (comparison), SixArm/TreeCellCoordinates/OmegaCellTreeN, native pairing and rotation lemmas. External comparison: P. Arrighi, V. Nesme, R. Werner, *Unitarity plus causality implies localizability*, JCSS 77 (2011), 372–378, https://arxiv.org/pdf/0711.3975, Theorem 1 pp. 374–375 and Corollary 1. Their representation theorem assumes a linear causal unitary on a quantum-labeled graph and yields neighborhood-local gates with ancillary encoding. Our contact is state-dependent and not asserted linear; its geometry is an encoded grid on a common named carrier. The external theorem neither selects this grid nor establishes Omega physical causality. It is a comparison, not a premise.

## Implementation and build evidence

Eight new modules: TagTransport, TagDependence, TagSeparation, TagWindows, ContactSelection, TagFiniteAgreement, PreparedMarkers, ArrivalTiming. Support modules recompiled from the exact pinned sources in an isolated output directory. See replay.txt, build.log, kernel.log, axioms.log (collectAxioms for every constant of the 17 rebuilt study/candidate modules including private and generated constants), and source-scan.log. Axiom audit implementation is inert text, not imported by proof modules. All 17 module builds and 17 leanchecker runs exit 0 without warnings; 1,151 constants audited, 287 from the eight new modules. Only propext and Quot.sound. The first audit correctly refused to report unused ModeClock because it was not imported by the endpoint; audit-first.log records this error. The final standalone audit explicitly imports the four separately rebuilt comparison supports, then enumerates all 17. No proof code change or gate relaxation. No production changes or registration.

## Result and remaining obligations

Candidate-ready for the mathematical scope of CL-295: native control-product contact, repetition without an externally timed switch, exact finite observation and localization tests, and a constructive delimitation of the dependence on the grid and prepared crossing. The task gives a choice of deriving the trigger from the carrier or delimiting that dependence. We take the latter, with a same-state counterexample to uniqueness of the grid among these valid norm-preserving updates.

Neither the site/prescribed grid nor its encoded adjacency is physical geometry derived from Omega. Neither actual whole-carrier infinite autonomous extension, an independently localized interacting body, directional energy exchange nor physical recoil or intrinsic synchronization follows; the contact preserves the two directional tag norms separately. Those substantive stronger questions are existing CL-291 (autonomous extension and tails), CL-296 (elastic transfer, recoil and continuously transported clock), CL-297 (relative scattering), CL-298 and CL-299 (work, recoil, clock). They are not closed or replaced by this candidate. The local CL-295 observation and prepared localization scope is fully tested and bounded; independent review/acceptance and integration remain required.

## Integration and paper placement

Paper D2 autonomous contact with Paper H comparison. Register/reuse stock contact port and its native support exactly, then integrate the eight new modules, preserving theorem statements and hypothesis distinctions. No global physical-space or measurement interpretation is asserted.
