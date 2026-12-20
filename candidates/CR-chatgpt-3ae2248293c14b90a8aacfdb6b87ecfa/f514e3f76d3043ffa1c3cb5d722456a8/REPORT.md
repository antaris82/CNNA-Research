# CR-chatgpt-3ae2248293c14b90a8aacfdb6b87ecfa | Does memory itself prevent a second write?

## Statement and scope

Lean 4.35.0. Reservation base 4e0e86bdd90821da32df986894b7c15c2fc77b99. Fix any pin p, binary site g (internal arity zero) and native protected round W at parameter f. In TrainLedger.ProtectedWrite, writing lane b on the step following n means that a nonzero amplitude is present at the fresh age and can still be read from its own cut at the appropriate shifted age after every further number m of rounds. This is stronger than observing nonzero energy, and uses the existing calibrated packet pairing. A distinguishable stored coordinate is the operational record under test. Other notions of a macroscopic outcome remain open.

## Reuse and dependencies

Parent CR-chatgpt-56640a52a9cd412787f4334c28c6f63f established a unique oldest label, two occupied cuts on externally concatenated inputs, and constraints on globally pairing-preserving maps. The present test compares interventions at fixed subsequent input and constructs autonomous arrivals without a new choice at each step. The four isolated prerequisites and SHA-256 hashes appear in support.tsv. The native imports use Phase3_0184.GenesisDRPProtectedBridge (ff_drp_exact_regional_update, ff_drp_protected_driven_block), Phase3_0184.GenesisDRPProtectedTrain, Phase3_0186.GenesisDRPBankNoDrain and Phase3_0187.GenesisDRPPortInverse (ff_drp_port_inverse_backward). Search also covered the protected burst, stationary port, source calibration, access, older no-drain, entry obstruction, CL-214 and Paper H order sources. The old lower bound on stored energy alone does not determine a fresh coefficient. The fixed aperture comparison tests deterministic rules whose positive decisions have finite evidence in specified views.

## Derivation and countercheck

ChatGPT is the sole proof author of all five modules and prior isolated support. EventOrderDraft is read from the original Paper H report introduced in 95d4fbe5a3ce4848c95b3a5da02c3a9d4366c42e. The three memory modules are from 4e0e86bdd90821da32df986894b7c15c2fc77b99. Geometric separation in input_dark uses the native methods of GenesisDRPSourceCalibration, GenesisDRPProtectedBridge and EventOrder.bank_dark. The earlier ChatGPT CL-214 ordered count discussion motivates the new block test. No other actor supplied a proof. No dependence on the reopened Nat-based comparison modules remains.

### Intervention and energy

For any current state x, lane b and n,m, the read at age m after n+1+m rounds equals the source coordinate at round n. Adding any pre-existing finite packet train to x leaves this read unchanged. Its own contribution shifts past the fresh slots. By strong convergence the result for write occurrence extends to every strong sequential limit of such trains (closed_no_veto). Neither finiteness of the subsequent input nor orthogonality of x and memory is needed for occurrence. Under the additional hypothesis of zero initial cross pairing in the given cut the two energies add exactly (closed_cut_ledger). For arbitrary perturbation r, erasing a fresh amplitude a requires E(r−z) ≥ 2a² for every such strong-limit memory z (veto_cost). This distinguishes a stored trace from an additional active input.

### Autonomous checks

* AutonomousWrites.raw_rewrite uses f = TreeN.one, source mouth and transverse state zero, one unlabeled inlet mode [1,0] and one ordinary unit bank pulse on either b. Both registers start dark. After one round the opposite cut is zero and the first packet reads one. At round 2+n the old read is still one at n+1 and both fresh coordinates at age n equal q. The exact identities q ≠ 0 and 2q = ffDRPCQ give q = −3/8 since ffDRPCQ = 2/8−1. Total energy is unchanged. No second label or second injection was supplied. The competing input energy was present initially.
* A separate inverse-port construction realizes every finite real emission word by a single initially register-dark vector. For any prefix, its reversed train is already stored, and the unspent suffix is a dark source. The total energy is the sum of 2(a²+d²) over the prepared pairs. Thus either arrival order is possible, with the old label retained and the other packet written. For two opposite unit pulses each cut eventually holds exactly two and the total is four. The word is encoded in the preparation. This is reachability, not spontaneous choice.
* RecordedRanks.simultaneous proves both protected writes for a balanced first pair and any prepared suffix. For a finite block with counts u,v, k repetitions yield recoverable counts ku,kv in the actual final coordinates, including blocks constructed for every pair of counts. Repeating one fixed label produces only that label. These conditional count identities allow incompatible frequencies at identical per-pulse energy. They give no preferred traversal or probability law. The more general ordered rank comparison remains with CL-214.

### Limits on a veto

WriteRectangle uses only four trials, empty, new only, old only and both, with a common background. The sum of the four squared edge distances minus the two squared diagonal distances is exactly the squared norm of the vector parallelogram defect. Preservation of the six distances forces every additive probe to show the same incremental response in both memory conditions. If the old input alone leaves the fresh probe neutral it cannot suppress a calibrated response. This includes affine isometries, without a global linearity assumption. For an entire projected veto the defect energy must pay at least the projected calibration gap (veto_price). Individual energy preservation alone does not imply these six equalities.

LocalVeto uses a different hypothesis. If a positive fresh write on a blank calibration can be certified by the source and finitely many packet reads, a sufficiently old record escapes that test. Even including total and both cut energies fails under additional calibration on a packet-empty contrast. Lag distinguishes that pair. The stronger lag test uses an unadvanced staged packet and requires explicit acceptance on that control. Those stronger calibrations do not follow from the virgin trial. These results leave other observables and unbounded memory access open.

## Primary sources

The original primary definitions at the base above supply all premises. In PHASE_III see Phase3_0183/GenesisDRPStationaryPort.lean lines 202–206, Phase3_0184/GenesisDRPProtectedBridge.lean lines 375–398, 471–779 and 1068 onward, Phase3_0186/GenesisDRPBankNoDrain.lean lines 58–80 and 158–170, and Phase3_0187/GenesisDRPPortInverse.lean, ff_drp_port_inverse_backward. The distance identity is proved directly by the native pairing and a kernel-checked polynomial certificate. No external empirical result or priority claim is used.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT from this directory on a clean checkout of the reservation base. See build.log and axioms.log for the pinned dependencies, targeted Lake invocation, lean -j1 -DwarningAsError=true, leanchecker per module and axiom checks. The final replay rejects forbidden arithmetic types and proof escapes. An earlier unsealed count prototype was replaced with TreeN arithmetic after the independent CL-214 review. No full production build is asserted.

## Result and remaining obligations

The native veto hypothesis is refuted on the specified records. The family of admissible active modifications is narrower than arbitrary norm-preserving dynamics. Nonblocking child CR-chatgpt-89f8fc4f0e1f4043a58ee4b886ab5c2f tests a nonlinear transfer of the subsequent response to a packet-invisible mode on this carrier. Whether such a mechanism is executed, excludes every physical second event or yields unique outcomes on symmetric simultaneous inputs is not asserted here.

## Integration and paper placement

Paper H, storage and eligibility, with detector counterexamples in E and local observation in F. Integrate the verified prerequisites or checked replacements first. TrainLedger and AutonomousWrites precede RecordedRanks. LocalVeto and WriteRectangle are separate tests. Preserve the difference between mathematical record and physical event in any catalogue or manuscript update. Candidate only, no integration or independent acceptance.
