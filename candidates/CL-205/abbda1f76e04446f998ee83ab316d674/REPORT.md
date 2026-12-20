# CL-205 | Lorentz generators, a binary count and its exact rotation

## Statement and scope

The named completion at any pin has a positive pairing. A supplied four-frame also carries the reflected form of signature (+---). For signed bivectors we test energy skewness, the joint kernel and joint commutant of a generating pair. For the actual binary O6 arm we compute the stabilized count derivation on every matrix unit and on the first boost. Native Lean 4.35.0, base 24afce0a3749faf2ae04baff49bab46b81127d3b. The binary hypothesis is site.arity = TreeN.zero.

## Reuse and dependencies

The replay reads ten precisely pinned Paper G sources in support.tsv in order. The direct dependency GGlobalClockDraft defines globalClock by eventual equality of commutators with finite clockCut. CL-202 remains independently reviewable. The Lie draft uses G666 and G717. The arm test uses p3jb_block_dyad and ff_buffer_arm_gram. A search of the G and H drafts and the native signed-frame sources found the first-mode witness in HArmBoostDraft. ArmRotation extends this to all inputs by dyad_derivative, arm_turn_eq, arm_turn_skew, arm_frame and arm_turn_square. G657 supplies the simple-action square. No identification of the G666 marked shell with the arm frame is used.

## Derivation and countercheck

ChatGPT is the proof author, including the reused Paper G sources at b958a99 and both Paper H drafts introduced in 2361ca5. HLorentzClockDraft.lean and HArmBoostDraft.lean are unchanged copies from knowledge/reports/PAPER_H/lie at the base. ArmRotation.lean is new. These earlier proofs and the current replay are not independent review.

For any generating pair, propagation through the signed brackets and separation of the first axis yield scalar action on the frame and the matching scalar on all four coordinate functionals. The joint kernel is the frame complement. Positive skewness is equivalent to three vanishing boost coefficients. An energy-skew commuting operator vanishes on the frame, while a commuting finite orthogonal history squares to the identity there. The complement is not constrained by that last assertion. The explicit mark lists [0], [0,1], [0] ensure the pair test has instances.

Write E_mn u = X_m B(X_n,u). Choose a stabilizing cut beyond m and n. Its symmetry and two eigenvector equations give δ(E_mn) = (N_m − N_n)E_mn on the full carrier. Equal indices give zero and reversing the indices reverses the weight. Thus the represented δ(E_01 + E_10) is J = E_10 − E_01. It turns X_0 into X_1, X_1 into −X_0 and annihilates their orthogonal complement. Its square is the negative orthogonal plane projector. The original signed boost is not energy-skew. All cuts containing both modes fail the boost commutation test. The derivation is algebraic, with a cutoff per input.

## Primary sources

The definitions and native lemmas at the stated Git base are the primary mathematical sources, in particular G659, G666, G716, G657 and the pinned binary draft. For physical comparison see C. J. Fewster and K. Rejzner, *Algebraic Quantum Field Theory – an introduction* (2019), https://arxiv.org/pdf/1904.04051, A3–A4, PDF page 14. Covariance transports the net with a group action. Our commutant condition is a stronger invariance test for individual operators. Failure of commutation alone does not refute covariance.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT from here using a clean worktree of the stated base. The driver takes the exact support files, builds the required native olean targets with Lake, compiles all thirteen isolated modules with warnings as errors, runs leanchecker on each and enumerates their declarations including generated and private constants. It also executes #print axioms for the candidate theorems. See build.log and axioms.log. The replay uses the native cache. No comparison build or full production build is asserted.

## Result and remaining obligations

The native CL-205 tests are solved at candidate level. The rotation and its square strengthen the requested first-input calculation. A separate nonblocking follow-up CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c tests dynamics, spatial response and causal clocks. No derivation of a preferred frame, elapsed seconds, a Poincaré action, a global implementation of the derivation or an exclusive outcome is claimed.

## Integration and paper placement

Paper H, signed Lie action and clocks, with a cross-reference to the Paper G count. Integrate the pinned prerequisites in dependency order or rebind to independently verified equivalents before adding the arm module. Keep CL-204, CL-202, CL-207 and the new extension separate. This candidate has no production imports, release decision or independent acceptance.
