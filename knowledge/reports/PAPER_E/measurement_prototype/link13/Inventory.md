# Sources, scope and alternative constructions

[Joint proof](Link13Record.lean) · [Rotation](Rotation.md) · [Oscillator](Action.md) · [Echo and timing](Time.md) · [Build inputs](../links/README.md)

The links below point to [the parent](https://github.com/antaris82/CNNA-Research/tree/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d). The Git trees were compared with [main at the time of the inventory](https://github.com/antaris82/CNNA-Research/tree/7ef247a5cfc0cb21f40a97943c1557bd5d66c9d6). All 1,338 paths in the three external inventories have identical Git blobs at these revisions. The proof files in the present study require the review branch. This is a targeted map of interfaces, not an assertion that all modules in the repository were rebuilt or read line by line.

In the tables, “input” means listed in the product or upstream inventory, “study” is part of the earlier Paper E package. Other entries are contextual references. A transitive import alone does not establish a physical identification.

## Port, oscillator and complex structure

The signed action is checked on the actual port. The oscillator witness plane is transferred by an isometry of that plane. Global spectral sectors and a common complex action preserving every cut in the apparatus are separate questions.

| Module | Role |
|---|---|
| [G571HaarComplexSpectralFiber.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G571HaarComplexSpectralFiber.lean) | input |
| [G572HaarSpectralCliffordPlane.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G572HaarSpectralCliffordPlane.lean) | input |
| [G673HaarIntrinsicComplexForm.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G673HaarIntrinsicComplexForm.lean) | input |
| [G726HaarComplexSupport.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G726HaarComplexSupport.lean) | input |
| [R230_CommutatorSupport.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R230_P55_COMMUTATOR/R230_CommutatorSupport.lean) | input |
| [R231_GlobalComplexSpectrum.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM/R231_GlobalComplexSpectrum.lean) | input |
| [R234_ResponseStepCore.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R234_RESPONSE_STEP/R234_ResponseStepCore.lean) | input |
| [R234_ResponseStepSpectrum.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R234_RESPONSE_STEP/R234_ResponseStepSpectrum.lean) | reference |
| [R235_ResponseNonperiodic.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R235_RESPONSE_NONPERIODIC/R235_ResponseNonperiodic.lean) | input |
| [R237_DiscreteMotion.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_II/RESEARCH_R237_GENESIS_DYNAMICS/R237_DiscreteMotion.lean) | input |
| [ScreenRegister.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/lorentz/ScreenRegister.lean) | study |
| [Pilot12Run.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Run.lean) | study |
| [ExistingComplex.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/register_complexity/existing_complex/ExistingComplex.lean) | input |
| [Orientation.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype/Orientation.lean) | input |

## Clifford algebra, Lie action, spin and Zorn matrices

The proof uses the signed E34 action and an explicit axial double cover. The associative image suffices. The full derivation algebra of split octonions would need an extra dynamical action and an observable before it could affect the experiment.

| Module | Role |
|---|---|
| [G603MarkedShellSpinAction.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G603MarkedShellSpinAction.lean) | input |
| [G659HaarTwistedLieBridge.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/Interfaces/LocalGlobalBridge/Rootless_Global/G659HaarTwistedLieBridge.lean) | input |
| [CliffordBivectorLie.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/CliffordBivectorLie.lean) | input |
| [ZornAssociativeObstruction.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/ZornAssociativeObstruction.lean) | reference |
| [ZornCarrier.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/ZornCarrier.lean) | input |
| [ZornDerivationLie.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/ZornDerivationLie.lean) | input |
| [ZornG2Structure.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/ZornG2Structure.lean) | reference |
| [ZornProduct.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/LocalStars/Algebra/LocalStar/ZornProduct.lean) | input |
| [MarkedAlgebras.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0126/MarkedAlgebras.lean) | input |
| [ZornQuaternion.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0137/ZornQuaternion.lean) | input |
| [CRbb48f6c0ScreenSpin.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0252/CRbb48f6c0ScreenSpin.lean) | reference |
| [CR53d36368HelicityTest.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0254/CR53d36368HelicityTest.lean) | reference |

## Transport, null screen and field descriptions

The characteristic wave identities and the paired radiation channels provide comparison operators. An intertwiner taking H4 rows and H12 capture to those channels has not been proved. A travelling mode on an unfolded optical path is sufficient for the echo theorem.

| Module | Role |
|---|---|
| [CR66c3a130ConeTime.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0246/CR66c3a130ConeTime.lean) | input |
| [CR270e0dabChannelFlight.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabChannelFlight.lean) | reference |
| [CR270e0dabChannelIdentification.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabChannelIdentification.lean) | reference |
| [CR270e0dabHaarScreen.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabHaarScreen.lean) | reference |
| [CR270e0dabMaxwellChannel.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabMaxwellChannel.lean) | reference |
| [CR270e0dabMobileFrame.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabMobileFrame.lean) | reference |
| [CR270e0dabNullScreen.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabNullScreen.lean) | input |
| [CR270e0dabPacketScreen.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabPacketScreen.lean) | reference |
| [CR270e0dabPairedRadiation.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabPairedRadiation.lean) | reference |
| [CR270e0dabSwitchArea.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0251/CR270e0dabSwitchArea.lean) | reference |
| [CRbb48f6c0LoopScreenBridge.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0252/CRbb48f6c0LoopScreenBridge.lean) | reference |
| [CR53d36368PhasePackets.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0254/CR53d36368PhasePackets.lean) | reference |
| [FrontArrival.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/front/FrontArrival.lean) | study |
| [CoupledInlet.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/readthrough/CoupledInlet.lean) | study |

## Two time components, internal rates and receiver age

A derivation on a response algebra, the two phase samples in TimePair, the two null components, the marker, the bank and the number of used cells play different roles. Neither the global clock commutator nor the collision rate fixes a conversion to seconds. See Time.md for the precise identifications.

| Module | Role |
|---|---|
| [CL205GGlobalClock.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0244/CL205GGlobalClock.lean) | reference |
| [CR56640a52MemoryDuration.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/PHASE_III/Phase3_0247/CR56640a52MemoryDuration.lean) | input |
| [Clock11Bank.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Bank.lean) | study |
| [Clock11Duration.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Duration.lean) | study |
| [Clock11Pace.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Pace.lean) | study |
| [Clock11Scale.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Scale.lean) | study |
| [Pilot12Clock.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Clock.lean) | study |
| [Pilot12Order.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Order.lean) | study |
| [PacketTime.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_E/register_complexity/temporal/PacketTime.lean) | input |
| [ClockAxis.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean) | reference |
| [BornClock.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_H/born_reduction/BornClock.lean) | input |
| [TimePair.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_H/omega_regime/lean/TimePair.lean) | reference |
| [ModeClock.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_H/relational_motion/src/ModeClock.lean) | input |
| [RelativeClock.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/knowledge/reports/PAPER_H/relational_motion/src/RelativeClock.lean) | input |

## External continuum comparisons

These Mathlib bridges are outside this build. No result here uses a continuum spin-surjectivity theorem, a continuum oscillator limit or a dimensional action calibration from such a limit.

| Module | Role |
|---|---|
| [FoilSemiclassicalOscillator.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean) | reference |
| [SpinSurjectivity.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/SpinSurjectivity.lean) | reference |
| [Task11LorentzClifford.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task11LorentzClifford.lean) | reference |
| [Task7ComplexStructure.lean](https://github.com/antaris82/CNNA-Research/blob/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task7ComplexStructure.lean) | reference |

