# Audit of the active detector

Read manuscript sections 8.6–8.8 together with the statements below. The single collision and the train share the active element. They have different sources, clocks and preparation laws.

## 1. One release in a running detector

Start with [the statement of the witness](../window/WindowWitness.lean) and [the dynamics](../window/WindowMachine.lean). The initial state contains two identical charged elements and the CL-288 collision stream. Each arm uses its own cumulative analyzer score. The stored stream energy is counted once. The gate reads the score from the previous tick, without querying the other element. Both sides see nonzero input by the second update. The right transfer is complete at the third update and never repeats. The left stays ready at all times. This proof determines the state at every update. It does not choose an observation time and then prescribe the record.

The two settings below use exactly the same stream and gains. The gain 512 is a sufficient choice. Minimality is not asserted.

| Onset on each side | Tick 2 | Tick 3 and later | Native theorem |
|---|---|---|---|
| $1/2$ | Both ready | Right record of increasing age, left ready | `Binary.witness`, `Binary.lamp_witness` |
| $1/4$ | Two new age-one records | Old records are transported | [`Binary.double_release`](ThresholdControl.lean), `contact_old` |

The onset control holds the source fixed. The score for either side when update two begins is $63/128$. It lies between the two onsets. The earlier conclusion that a passive receiver need not choose one side survives unchanged. The active transfer law and this preparation together select an outcome. [Details, a second limiting family and a partial-release test](../window/README.md).

## 2. Capture and repeated release

Dot’s three [supplied modules](../dot/) are unchanged. In the following, addresses, cell chart, rotations and the protected record cuts are those of the source files. A station is specified by its tapped coordinate. The proof does not identify a detector body occupying a region of spacetime.

| Step | Check | Quantifiers and assumptions |
|---|---|---|
| Transport and ranging | [CoupledRange](../readthrough/CoupledRange.lean) | The original one-component ballistic point never reaches a cell on its left. A two-sided point ranges in both directions. `slot_location` identifies when a protected tap reads the positive-distance front, including subsequent aging. |
| Absorbing receiver | [CoupledTrace](../readthrough/CoupledTrace.lean), [CoupledInlet](../readthrough/CoupledInlet.lean) | The full pairing is preserved on the passive part. The unperturbed upstream characteristic gives each stored signed amplitude at any later age. The prepared inlets stay empty, and each incident direction is cleared at the tap. |
| Reference writer | [CoupledWriter](../readthrough/CoupledWriter.lean), [CoupledLedger](../readthrough/CoupledLedger.lean) | The launch is programmed from the writer, which is not a second energy source in the bench. At any time the sum of twice the squared local amplitudes is the retarded writer reading. The factor two accounts for the writer's duplicate modes. |
| Detector law | [WindowGate](../window/WindowGate.lean), [WindowRelease](../window/WindowRelease.lean) | The control is the local excess. The clamp and square roots define a reflection followed by a fixed protected step. Full transfer is proved for $Kx\ge1$. No threshold test on arbitrary real data is called. |
| Actual finite supply | [FiniteBench](FiniteBench.lean) | `step` is a time-independent function on a product of the captured field, used elements and unused pairs. It freezes on exhaustion. `closed_budget` includes all unused pairs. The controller reads the entire local store in one tick. |
| Eliminate the ledger | [ActiveTape](ActiveTape.lean), [ActiveBlocks](ActiveBlocks.lean) | `fresh` uses output-cut energies of earlier elements. There is no integer counter in `step`. On the proved traces, the reference counts occur only in the verification of the outputs. The expression $Y-P(M+1)$ is a chosen feedback law that encodes a one-unit target. |
| Common gain | [UniformGain](UniformGain.lean), [BenchProtocol](BenchProtocol.lean) | `finite_prototype` gives one ballistic transport and a finite lower bound for each horizon. The gain index and preparation refinement may then be independently increased. The chosen onset price is $P=2G$ in paired writer units, including for the sufficiently refined launches. |
| Actual records | [Clicks](Clicks.lean), [Retention](Retention.lean) | `Protocol` specifies four full states per arm per block. `two_settings` proves it. `exclusive` applies to blocks 1 through the last index. `silent` treats block zero. `retained` follows an individual output while supplies last. `equal_control` excludes asymmetric responses under identical drive histories. |
| Executable output | [BinaryGain](../execproof/BinaryGain.lean), [BenchProtocol](BenchProtocol.lean), [Clicks](Clicks.lean) | `certified_iff` characterizes the finite sufficient condition. `certified_settings` turns a successful Boolean test into the two state protocols. `executable` identifies the two output vectors with the computed early and late bits under the pattern theorem. |

Use $N=n+1$ blocks. On arm $i$ the four fresh elements have raw arrival labels $4k+a_i+1,\ldots,4k+a_i+4$. `atRound` takes the zero-based predecessor of an arrival label. To cover both arms take $L\ge4N+\max(a_A,a_B)$. The final time can be increased by loading more ready elements at the start. In the terminology of the paper a mark is the **fresh** projected record, not another count of each already lit element.

## 3. Test the order of quantifiers

1. [NeedGain](../readthrough/NeedGain.lean) pairs the controlled state with Ready. An exact unit transfer forces the clamped fraction to be one. No arbitrary-real trichotomy is needed.
2. [NoGlobalGain](../readthrough/NoGlobalGain.lean) rules out a fixed positive lower margin on every sufficiently late positive-count remainder using simultaneous return. The contradiction uses a double-negated return. It does not compute a first bad index.
3. [NoSaturation](../readthrough/NoSaturation.lean) shows why testing only requested increments does not restore a uniform guarantee. While the count is constant the post-contact remainder cannot decrease.
4. [NoExactTrace](../readthrough/NoExactTrace.lean) derives the necessary margin from the actual finite bench. For either setting and every fixed nonnegative gain, the exact ideal state sequence cannot hold for all finite lengths, even with arbitrarily many precharged elements. The stronger [return argument](../numerics/Recurrence.md) now excludes every eventually exclusive sequence for the same fixed-gain H11 protocol on the ideal rotor. It does not cover changed laws.

The lag theorem is for the counting rule. The new family realizes each finite prefix with suitable resources. It supplies no long-time lag theorem for one fixed-gain running detector. Comparing raw times before and after the fibre change is a separate calculation.

## 4. Limits of the physical claim

The gate has a pairing-preserving action for a common control. With different controls giving full transfer versus no release, `cross_defect` proves that preserving the signal pairing leaves a missing cross term of two on the direct sum with the element. Norm conservation on each individual trajectory does not establish a linear unitary joint dynamics. The detector makes a one-way measurement of a score. Microscopic back-action, finite-bandwidth access to the score, energetics of reset, macroscopic stability and the relation of these mode norms to joules remain open.

An identical onset rule also needs justification. The experiment has a herald, many empty trials and rare simultaneous clicks. Neither the collision nor the train supplies those data. There is no identification of the release with an avalanche, a one-photon source, a Bell test or a universal Born law. The block train uses a rotating direction. If both input histories are equal, identical elements with the same initial conditions give equal outputs.
