# CR-chatgpt-56640a52a9cd412787f4334c28c6f63f | One memory, a clock and a record

## Statement and scope

Parent CL-214. Native Lean 4.35.0 at 85fc253faf60033de805c4f88f136ea3b1addbd5. For any pin p, binary site g (internal arity zero) and parameter f, take the existing protected round W = ffDRPProtectedRound p g f on the named energy completion. The state alone can encode an age and the content of a first contact. The two fixed register cuts need not have exclusive support. A specific observation of the oldest packet can be unique even while both registers stay occupied. No rule is assumed that equates the oldest packet with a physical outcome.

Use three separate tests.

1. An internal clock is an age relation on the present vector. It must determine a unique index on its stated domain, and advance under the very same W. Ordered age is weaker than a calibrated physical duration.
2. An origin is an occupied slot with no older occupied slot. Its payload is the pair of measured coordinates. A first label exists if that payload has exactly one nonzero lane. Newer slots are unrestricted.
3. Exclusive register support means a nonzero cut and an exactly zero opposite cut on the whole state. It is an explicit test of one proposed representation of an event. Presence of energy alone is not a definition of detector eligibility.

## Reuse and dependencies

The production results are in PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean (ff_drp_protected_iterate, ff_drp_forever_fixed_energy, ff_drp_exact_regional_update), GenesisDRPProtectedTrain.lean (ff_drp_protected_train_write and advance) and Phase3_0186/GenesisDRPBankNoDrain.lean (regional coordinates, ff_drp_bank_older_coordinate_exact and rounds pairing). The replay verifies the two SHA-256 pins in support.tsv. EventOrderDraft is the CL-214 source needed for packet_dark and bank_dark. ConeTime comes from CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c and supplies a specified longitudinal cone, reciprocal positive null rescalings and an invariant interval.

Duplicate search included Phase3_0159/GenesisEntryObstruction.lean (additively closed preparations, one first-entry probe), Phase3_0196/GenesisDRPExclusiveDistance.lean (distance to an exclusive shell), the existing train and no-drain lemmas, and the Paper H order and coupling drafts. This candidate uses state reconstruction, an oldest-slot characterization and arbitrary calibrated histories. It includes a comparison at unequal settling times, a common dark reference, a quantitative bound and a time calibration obstruction. These claims are separate from the older one-step results.

## Derivation and countercheck

Sole proof author ChatGPT, including the two reused isolated sources. EventOrderDraft was introduced at 95d4fbe5a3ce4848c95b3a5da02c3a9d4366c42e with its CL-214 attribution. ConeTime was submitted by ChatGPT at 002b518f08573221a40850932db64f267928f84e. All five modules are new. Production lemmas are imported unchanged. These tests are not independent review.

### What the actual state remembers

Write D(x,b,j) for the normalized packet pairing at lane b and age j. The native update has D(Wx,b,0) = source(x,b) and D(Wx,b,j+1) = D(x,b,j) on every input. Hence the following two facts hold for every row predicate Q. The choice of Q is exposed.

* MemoryOrigin.exact_birth gives an origin at zero exactly when the source qualifies and no old row qualifies. MemoryOrigin.advance_iff gives an origin at j+1 with payload v exactly when the previous state had that origin at j with the same v. The origin, if present, is unique. The converse prevents inserting spurious births at positive age. Theorem forever iterates the equivalence. There is no assumption of a last occupied index on arbitrary infinite states.
* For Q = Lit, a row is occupied if its two coordinates are not both zero. Take a nonzero first pair v and any finite list of later real pairs xs, stored newest first, followed by n silent rounds. The origin has age length(xs)+n and content v. By oldest_label_iff, a unique first label b exists exactly if v is nonzero only on b. A first pair with both coordinates nonzero never acquires a single first label through later writes. No universal Boolean decision of real zero is asserted.

MemoryTrain.read_all obtains every coordinate of a finite train, with zero padding. The actual incoming banks implement the prepends. For pure unit pulses the state determines the entire history and tick count. An initial zero pulse is indistinguishable from no pulse. On pure trains, exclusive support after any silent delay is equivalent to b having occurred and its competitor never having occurred. The theorem one_origin_two_records combines both tests on one state. With first b and then !b, arbitrary silent delay n gives exactly one earliest label at age 1+n and both registers nonzero. Their energies are (2,2) in either order. The age-resolved data separate the orders. In contrast, the unresolved factors of one CL-214 writer commute. The two experiments differ by a real intervening register advance. For symmetric trains no total Boolean selector of the complete coordinate profile can be exchange equivariant at the symmetric profile.

### Autonomous orbit and duration

PacketAge uses the first register mode of slot 2(n+1), not the external iteration argument, as a probe on the projected vector. For input bank [a+d,a−d], call the state after n+1 rounds x(n). At probe k the two samples are exactly δ(k,n)(a,d). For nonzero input this fixes the unique age n. One further W advances that age while preserving total energy. The two cuts carry constant energies (2a²,2d²). The whole orbit Gram array is 2(a²+d²)δ(n,m).

| Amplitudes | Actual bank | Two register energies | Gram array | Age |
|---|---|---|---|---|
| (5,0) | [5,5] | (50,0) | 50δ(n,m) | n |
| (3,4) | [7,−1] | (18,32) | 50δ(n,m) | n |

Thus even the full Gram array together with the age graph fails to determine permanent exclusive support. These are different preparations. There is no claim of two evolutions from the same complete initial state.

MemoryDuration.finite_blind proves that two fixed cut energies plus both samples up to any fixed K are identical at all ages above K. This excludes only reads factoring through those observations. For any functional of the two norms squared and their pairing, every strictly ordered pair of orbit states gives the same answer. If this answer has to add across intermediate states it is zero (additive_duration_zero). Accumulating the answer on successive edges instead gives a constant tick sum from a specified reset (accumulated). The edge choice and the positive unit are extra data.

For each positive duration u, put the elapsed amount on both null coordinates and apply any supplied longitudinal boost. The date is unique for this choice on the nonzero orbit. Causal reachability equals the recovered age order. The squared interval per step is u² in every such frame. Units 1 and 2 give identical order but squared intervals 1 and 4 even after independent boosts. Thus the comparison does not fix a proper-time scale. It says nothing about which physical contact triggered a writing round or how distinct detectors synchronize.

### Why changing the common writer alone may fail

JointWriter.forced_add and forced_scale derive linearity from preservation of every real pairing, with no surjectivity assumption. For any family U(n) of such maps, suppose calibration inputs x and y eventually have opposite exclusive records, possibly with different onset times. Their sum eventually has both cuts nonzero. For any coefficients a,d with witnessed inverses, and arbitrary c, the same follows for ax+dy+cr when the reference r is eventually dark on both cuts. This includes compensation for a common dark offset. No assumption of equal settling times or a fixed generator is needed. A claimed universal application requires these mixtures to be admitted preparations. Energy conservation of individual inputs alone does not imply the pairing premise.

A quantitative test uses the parallelogram identity. For either cut energy E, E(x) ≤ 2E(x+y)+2E(y). When calibrated signals eventually exceed 4t and cross leakage is at most t on both sides, the unscaled sum cannot have even arbitrarily late visits with either energy at most t. This bound concerns the indicated sum with the indicated calibration margins. It supplies no physical threshold. The proof does not rule out nonlinear eligibility, conditioning, other observables or dynamics outside the stated class.

## Primary sources

The original native definitions and proofs at the base above, especially GenesisDRPProtectedBridge.lean lines 375–398, 443–463 and 1068 onward, GenesisDRPProtectedTrain.lean lines 16–49, GenesisDRPBankNoDrain.lean lines 58–78 and 158–170, and G556/G566 (pairing separation and parallelogram), supply the mathematical premises. The project-specific question about the time of a detector response is motivated by [TomS, Einsteins Kisten, 18 December 2026, 19:23, page 6](https://www.physikerboard.de/topic,71596,200,-einsteins-kisten.html#416291), checked 20 December. A finite contact interval does not specify which points seed a detector cone. The forum supplies no mathematical premise. The earlier ConeTime possible_start and completion comparisons remain separate from the storage age.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT from this directory on a clean checkout of the base. See build.log and axioms.log. Targeted native Lake build with cache, all seven isolated module compilations with warnings as errors, leanchecker on each module, declaration census (505 constants including both supports) and #print axioms on the 73 candidate theorem endpoints passed. Only propext and Quot.sound are allowed. No full production build, external validation or independent acceptance is claimed.

## Result and remaining obligations

This closes the stated mathematical test at candidate level. Two nonblocking extensions address the missing physical steps.

* CR-chatgpt-3ae2248293c14b90a8aacfdb6b87ecfa tests actual veto, calibration, energy bookkeeping and competing arrivals beyond the pairing obstruction.
* CR-chatgpt-03dc414becd34a14a4168b9a4c443c15 tests a physically executable local read, calibration and synchrony. CR-chatgpt-490a618999d646098446181686acc2b4 remains the broader frame and contact assignment.

## Integration and paper placement

Paper H, local memory and detector time, with the register consequence in E and the clock comparison in F. Integrate the pinned prerequisites or independently checked replacements first. PacketAge precedes JointWriter and MemoryDuration. MemoryTrain precedes MemoryOrigin. This is an isolated attempt. Record source and registry bindings on actual independent acceptance and integration. No manuscript change or release is included.
