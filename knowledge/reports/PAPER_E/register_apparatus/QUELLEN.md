# Quellen und Beweiskette

Die Links beziehen sich auf den jeweiligen Checkout. Die [Quellprüfsummen](evidence/sources.sha256.txt) fixieren die ausgewählten Projektquellen. Die Übersicht erfasst die für die Herleitung herangezogenen Dateien. Den transitiven Importabschluss erzeugt Lake aus den beiden Importzielen.

## 1. Projektgrundlagen und bestehende Beweise

| Datei | Einstieg in Definition oder Beweis, Zeile |
| --- | --- |
| [G546HaarTrackedEnergyCompletion.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G546HaarTrackedEnergyCompletion.lean) | [`OmegaHaarNamedEnergyCompletion` · 70](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G546HaarTrackedEnergyCompletion.lean#L70) |
| [G549HaarCompletionEnergyAlgebra.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G549HaarCompletionEnergyAlgebra.lean) | [`omegaHaarCompletion_energy` · 125](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G549HaarCompletionEnergyAlgebra.lean#L125) |
| [G550HaarCompletionBilinearEnergy.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G550HaarCompletionBilinearEnergy.lean) | [`omegaHaarCompletion_pair` · 37](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G550HaarCompletionBilinearEnergy.lean#L37) |
| [G551HaarCompletionReminimization.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G551HaarCompletionReminimization.lean) | [`omegaHaarCompletion_reminimize` · 55](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G551HaarCompletionReminimization.lean#L55) |
| [G563HaarSectorReflection.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G563HaarSectorReflection.lean) | [`omegaHaarCompletion_reflection` · 10](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G563HaarSectorReflection.lean#L10) |
| [G564HaarReversibleResponseStep.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G564HaarReversibleResponseStep.lean) | [`omegaHaarCompletion_responseStep` · 10](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G564HaarReversibleResponseStep.lean#L10) |
| [G570HaarAngleEigenplane.lean](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G570HaarAngleEigenplane.lean) | [`omegaHaarAngleTransverse` · 16](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G570HaarAngleEigenplane.lean#L16) |
| [R248C_FormTailLift.lean](../../../../PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248C_FormTailLift.lean) | [`r248CEnergy` · 1204](../../../../PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248C_FormTailLift.lean#L1204) |
| [R248_ProfileTruncation.lean](../../../../PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248_ProfileTruncation.lean) | [`r248Arity` · 9](../../../../PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248_ProfileTruncation.lean#L9) |
| [R249_AncestorMatrix.lean](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_AncestorMatrix.lean) | [`r249Deep` · 17](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_AncestorMatrix.lean#L17) |
| [R249_BlockPairing.lean](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean) | [`r249Table` · 79](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L79), [`r249Amplitude` · 82](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L82), [`r249Eval` · 136](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L136) |
| [JointResponseInfiniteDefect.lean](../../../../PHASE_III/Phase3_0150/JointResponseInfiniteDefect.lean) | [`p3jdSpineWord` · 20](../../../../PHASE_III/Phase3_0150/JointResponseInfiniteDefect.lean#L20) |
| [JointResponseMatrixBank.lean](../../../../PHASE_III/Phase3_0150/JointResponseMatrixBank.lean) | [`p3jbBlock` · 18](../../../../PHASE_III/Phase3_0150/JointResponseMatrixBank.lean#L18) |
| [GenesisBilateralBuffer.lean](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean) | [`ffBufferMode` · 22](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L22), [`ffBufferSwap` · 25](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L25), [`ffBufferCycle` · 56](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L56), [`ffBufferWord` · 87](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L87), [`ffBufferStep` · 145](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L145), [`ffBufferRead` · 306](../../../../PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L306) |
| [GenesisLateralNamed.lean](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean) | [`FFLateralSite` · 129](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean#L129), [`ffLateralLimit` · 184](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean#L184), [`ffLateralOut` · 248](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean#L248), [`ffLateralIn` · 251](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean#L251), [`ff_lateral_limit_arrows` · 254](../../../../PHASE_III/Phase3_0172/GenesisLateralNamed.lean#L254) |
| [GenesisComplexCutObstruction.lean](../../../../PHASE_III/Phase3_0173/GenesisComplexCutObstruction.lean) | [`ffComplexCut` · 21](../../../../PHASE_III/Phase3_0173/GenesisComplexCutObstruction.lean#L21) |
| [GenesisPairedLateralEntry.lean](../../../../PHASE_III/Phase3_0174/GenesisPairedLateralEntry.lean) | [`ffPairedLateralStep` · 65](../../../../PHASE_III/Phase3_0174/GenesisPairedLateralEntry.lean#L65) |
| [GenesisMixedRecord.lean](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean) | [`ffRecordAngle` · 39](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L39), [`ffRecordTransverse` · 41](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L41), [`ffRecordMixedStep` · 44](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L44), [`ff_record_foreign_angle_mode` · 60](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L60), [`ff_record_foreign_transverse_energy` · 119](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L119), [`ffRecordSelfAmplitude` · 161](../../../../PHASE_III/Phase3_0178/GenesisMixedRecord.lean#L161) |
| [GenesisDRPStationaryPort.lean](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean) | [`ffDRPTrain` · 79](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L79), [`ffDRPNext` · 105](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L105), [`ffDRPEmit` · 108](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L108), [`ff_drp_port_step` · 111](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L111), [`ffDRPBank` · 127](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L127), [`ffDRPState` · 139](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L139), [`ff_drp_autonomous_round` · 144](../../../../PHASE_III/Phase3_0183/GenesisDRPStationaryPort.lean#L144) |
| [GenesisDRPProtectedBridge.lean](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean) | [`ffDRPRegisterSite` · 33](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L33), [`ffDRPRegisterLane` · 43](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L43), [`ffDRPRegisterMode` · 46](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L46), [`ffDRPRegisterCut` · 49](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L49), [`ffDRPRegisterPacket` · 52](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L52), [`reg_packet_norm` · 182](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L182), [`ffDRPNormTwoSwap` · 221](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L221), [`ffDRPWriteRegisters` · 258](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L258), [`ffDRPRecordAdvance` · 294](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L294), [`ffDRPStored` · 320](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L320), [`ff_drp_fixed_register_reads` · 330](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L330), [`ffDRPProtectedRound` · 375](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L375), [`ff_drp_protected_round_add` · 392](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L392), [`ff_drp_protected_round_isometry` · 835](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L835), [`ff_drp_protected_rounds_energy` · 847](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L847), [`ff_drp_protected_driven_block` · 1054](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L1054), [`ffDRPRecordCoordinates` · 1068](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L1068), [`ffDRPSourceCoordinate` · 1072](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L1072), [`ff_drp_exact_regional_update` · 1080](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L1080), [`ff_drp_record_coords_regional` · 1098](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L1098) |
| [GenesisDRPProtectedTrain.lean](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedTrain.lean) | [`ffDRPStoredTrain` · 16](../../../../PHASE_III/Phase3_0184/GenesisDRPProtectedTrain.lean#L16) |
| [GenesisDRPSharpPackets.lean](../../../../PHASE_III/Phase3_0184/GenesisDRPSharpPackets.lean) | [`ffDRPPacket` · 36](../../../../PHASE_III/Phase3_0184/GenesisDRPSharpPackets.lean#L36), [`ff_drp_packet_gram` · 42](../../../../PHASE_III/Phase3_0184/GenesisDRPSharpPackets.lean#L42) |
| [GenesisDRPBankNoDrain.lean](../../../../PHASE_III/Phase3_0186/GenesisDRPBankNoDrain.lean) | Import im geschützten Speicherpfad |
| [GenesisDRPProtectedBurst.lean](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean) | [`ffDRPBurstPlus` · 40](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L40), [`ffDRPBurstMinus` · 42](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L42), [`ff_drp_burst_stereo_split` · 44](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L44), [`ffDRPBurstAge` · 88](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L88), [`ff_drp_burst_capture` · 92](../../../../PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L92) |
| [GenesisDRPPortInverse.lean](../../../../PHASE_III/Phase3_0187/GenesisDRPPortInverse.lean) | [`ffDRPBackMouth` · 10](../../../../PHASE_III/Phase3_0187/GenesisDRPPortInverse.lean#L10), [`ffDRPBackMemory` · 14](../../../../PHASE_III/Phase3_0187/GenesisDRPPortInverse.lean#L14), [`ff_drp_port_inverse_backward` · 38](../../../../PHASE_III/Phase3_0187/GenesisDRPPortInverse.lean#L38) |
| [GenesisDRPSourceCalibration.lean](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean) | [`ffDRPCalibratedMouth` · 26](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L26), [`ffDRPCalibratedTail` · 30](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L30), [`ffDRPSourceOnly` · 39](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L39), [`ff_drp_source_enters_mouth` · 54](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L54), [`ff_drp_calibrated_recurrence` · 65](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L65), [`ff_drp_source_calibrated_vectors` · 130](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L130), [`ff_drp_source_calibrated_register_energy` · 180](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L180), [`ff_drp_source_initial_register_dark` · 198](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L198), [`ff_drp_source_effect_complete` · 253](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L253), [`drp_source_rounds_scale` · 299](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L299), [`ff_drp_source_span` · 317](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L317), [`ff_drp_source_basis_orthogonal` · 335](../../../../PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L335) |
| [GenesisDRPExclusiveRecord.lean](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean) | [`FFDRPExactlyOne` · 19](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L19), [`ffDRPRecordGain` · 40](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L40), [`ffDRPRecordE` · 44](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L44), [`ff_drp_calibrated_both_permanent` · 66](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L66), [`ff_drp_calibrated_balanced_common_rule` · 92](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L92), [`ff_drp_calibrated_no_equivariant_selection` · 102](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L102), [`ff_drp_binary_ternary_gain` · 155](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L155), [`ff_drp_binary_ternary_gain_nonzero` · 172](../../../../PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L172) |
| [CL214EventOrder.lean](../../../../PHASE_III/Phase3_0245/CL214EventOrder.lean) | Import im geschützten Speicherpfad |
| [CR56640a52MemoryTrain.lean](../../../../PHASE_III/Phase3_0247/CR56640a52MemoryTrain.lean) | [`channel` · 29](../../../../PHASE_III/Phase3_0247/CR56640a52MemoryTrain.lean#L29), [`source_dark` · 47](../../../../PHASE_III/Phase3_0247/CR56640a52MemoryTrain.lean#L47), [`profile` · 82](../../../../PHASE_III/Phase3_0247/CR56640a52MemoryTrain.lean#L82), [`read_all` · 87](../../../../PHASE_III/Phase3_0247/CR56640a52MemoryTrain.lean#L87) |

## 2. Alle lokalen Definitionen und Sätze in Importreihenfolge

Namensraum `LocalStar.Rootless.PortBridge`. Die [elaborierten Aussagen](evidence/statements.txt) folgen der Standardausgabe von Lean. Für Details sind die unten verlinkten Originalsignaturen maßgeblich.

### PortBridge

- [def `mu`](PortBridge.lean#L19)
- [def `radius`](PortBridge.lean#L20)
- [def `sine`](PortBridge.lean#L21)
- [theorem `radius_sq`](PortBridge.lean#L23)
- [theorem `circle`](PortBridge.lean#L30)
- [theorem `unit`](PortBridge.lean#L37)
- [theorem `rotation`](PortBridge.lean#L43)
- [def `memory`](PortBridge.lean#L55)
- [def `weightedPast`](PortBridge.lean#L59)
- [theorem `eliminated`](PortBridge.lean#L63)
- [theorem `history`](PortBridge.lean#L72)
- [theorem `pulse`](PortBridge.lean#L80)

### RegisterHistory

- [def `run`](RegisterHistory.lean#L21)
- [def `packets`](RegisterHistory.lean#L23)
- [theorem `finished`](RegisterHistory.lean#L26)
- [theorem `snapshot`](RegisterHistory.lean#L32)
- [def `fresh`](RegisterHistory.lean#L39)
- [theorem `write`](RegisterHistory.lean#L42)
- [theorem `older`](RegisterHistory.lean#L48)
- [theorem `all_writes`](RegisterHistory.lean#L54)
- [theorem `same_inputs`](RegisterHistory.lean#L79)
- [theorem `blank`](RegisterHistory.lean#L99)
- [def `trace`](RegisterHistory.lean#L105)
- [theorem `same_trace`](RegisterHistory.lean#L107)
- [theorem `no_exclusive_trace`](RegisterHistory.lean#L124)
- [theorem `both_nonzero`](RegisterHistory.lean#L133)
- [theorem `phase_control`](RegisterHistory.lean#L145)
- [theorem `opposite_write`](RegisterHistory.lean#L154)

### TraceCriterion

- [theorem `minus_c_ne`](TraceCriterion.lean#L17)
- [theorem `trace_iff`](TraceCriterion.lean#L24)
- [theorem `energy_iff`](TraceCriterion.lean#L39)
- [theorem `common_rule_iff`](TraceCriterion.lean#L47)
- [theorem `distinct_control`](TraceCriterion.lean#L62)
- [theorem `nontrivial_pair`](TraceCriterion.lean#L76)

### NormalizedReadout

- [def `normer`](NormalizedReadout.lean#L18)
- [def `axisX`](NormalizedReadout.lean#L19)
- [def `axisY`](NormalizedReadout.lean#L20)
- [theorem `normer_sq`](NormalizedReadout.lean#L22)
- [theorem `normer_ne`](NormalizedReadout.lean#L28)
- [theorem `pulse_scaled`](NormalizedReadout.lean#L34)
- [theorem `emissions`](NormalizedReadout.lean#L56)
- [private theorem `factor`](NormalizedReadout.lean#L80)
- [theorem `register_formula`](NormalizedReadout.lean#L87)

### DetectorBoundary

- [theorem `total`](DetectorBoundary.lean#L13)
- [def `device`](DetectorBoundary.lean#L41)
- [theorem `no_local_split`](DetectorBoundary.lean#L46)
- [def `armed`](DetectorBoundary.lean#L53)
- [theorem `unequal_seed`](DetectorBoundary.lean#L56)

### IntensityHistory

- [def `square`](IntensityHistory.lean#L17)
- [theorem `pair_square`](IntensityHistory.lean#L19)
- [theorem `square_writes`](IntensityHistory.lean#L24)
- [def `intensity`](IntensityHistory.lean#L43)
- [theorem `square_trace`](IntensityHistory.lean#L45)
- [theorem `square_trace_iff`](IntensityHistory.lean#L63)
- [theorem `no_intensity_split`](IntensityHistory.lean#L76)

### PairReadout

- [theorem `flip_input`](PairReadout.lean#L16)
- [theorem `flip_trace`](PairReadout.lean#L31)
- [theorem `mixer`](PairReadout.lean#L49)
- [theorem `paired_writes`](PairReadout.lean#L59)

### FullLedger

- [theorem `ledger_support`](FullLedger.lean#L18)
- [def `tally`](FullLedger.lean#L55)
- [theorem `tally_shift`](FullLedger.lean#L59)
- [theorem `tally_packet`](FullLedger.lean#L70)
- [theorem `finite_ledger`](FullLedger.lean#L88)

### ConcreteRun

- [def `apparatus`](ConcreteRun.lean#L13)
- [def `basePoint`](ConcreteRun.lean#L23)
- [def `halfPower`](ConcreteRun.lean#L25)
- [def `qc`](ConcreteRun.lean#L27)
- [theorem `site_angle`](ConcreteRun.lean#L29)
- [theorem `site_c`](ConcreteRun.lean#L34)
- [theorem `site_bounds`](ConcreteRun.lean#L39)
- [def `qGain`](ConcreteRun.lean#L48)
- [theorem `site_gain`](ConcreteRun.lean#L52)
- [theorem `one_run`](ConcreteRun.lean#L69)

### RunStages

- [theorem `stages`](RunStages.lean#L20)
- [theorem `local_balance`](RunStages.lean#L65)

