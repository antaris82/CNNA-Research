import Lean
import Phase3_0270.ActualBorn
import Phase3_0270.ActualReturns
import Phase3_0270.AffineLimit
import Phase3_0270.Anchor
import Phase3_0270.ArmSignal
import Phase3_0270.AtomTests
import Phase3_0270.Band
import Phase3_0270.Barrier
import Phase3_0270.BaselineScale
import Phase3_0270.BornAction
import Phase3_0270.BornApprox
import Phase3_0270.BornBoth
import Phase3_0270.BornClock
import Phase3_0270.BornCompression
import Phase3_0270.BornConclusion
import Phase3_0270.BornDistance
import Phase3_0270.BornEffect
import Phase3_0270.BornEscape
import Phase3_0270.BornFamily
import Phase3_0270.BornLimit
import Phase3_0270.BornNest
import Phase3_0270.BornProbe
import Phase3_0270.BornReadout
import Phase3_0270.BornRefinement
import Phase3_0270.BornStrong
import Phase3_0270.BornTail
import Phase3_0270.BornTerminal
import Phase3_0270.BornWeak
import Phase3_0270.BornWindow
import Phase3_0270.BoxStep
import Phase3_0270.Calibration
import Phase3_0270.Carry
import Phase3_0270.ContactDynamics
import Phase3_0270.ContactLimit
import Phase3_0270.ContactMerge
import Phase3_0270.Contacts
import Phase3_0270.Detector
import Phase3_0270.DiagonalInlet
import Phase3_0270.Drift
import Phase3_0270.EarlyInlet
import Phase3_0270.EnclosingCut
import Phase3_0270.FixedBoth
import Phase3_0270.Forward
import Phase3_0270.GainLaw
import Phase3_0270.GainTest
import Phase3_0270.Instrument
import Phase3_0270.IntrinsicCounter
import Phase3_0270.JointReduction
import Phase3_0270.LagFloor
import Phase3_0270.Latency
import Phase3_0270.LocalApparatus
import Phase3_0270.LocalGate
import Phase3_0270.MinimalArm
import Phase3_0270.NativeEuler
import Phase3_0270.Noise
import Phase3_0270.NullPair
import Phase3_0270.ObservationBoundary
import Phase3_0270.Orientation
import Phase3_0270.PairTest
import Phase3_0270.ParityHit
import Phase3_0270.PhaseSeparation
import Phase3_0270.PortScale
import Phase3_0270.PortWindows
import Phase3_0270.Preload
import Phase3_0270.Primitive
import Phase3_0270.ProbeCut
import Phase3_0270.ProbeDark
import Phase3_0270.ProbeFinite
import Phase3_0270.ProbeWindow
import Phase3_0270.Prototype
import Phase3_0270.RateRecovery
import Phase3_0270.Readout
import Phase3_0270.ReducedDecision
import Phase3_0270.RegisterRigidity
import Phase3_0270.RestartTest
import Phase3_0270.ReturnLaw
import Phase3_0270.ReturnStep
import Phase3_0270.Rigidity
import Phase3_0270.RunningMeter
import Phase3_0270.SeedBounds
import Phase3_0270.SeparateCells
import Phase3_0270.Settlement
import Phase3_0270.SingleArm
import Phase3_0270.Stability
import Phase3_0270.Stereo
import Phase3_0270.SyncOmega
import Phase3_0270.SyncRegister
import Phase3_0270.TailCounts
import Phase3_0270.TargetInlet
import Phase3_0270.Thinning
import Phase3_0270.Threshold
import Phase3_0270.TinyBounds
import Phase3_0270.Trajectory
import Phase3_0270.WarmStart
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let new : Array Name := #[`Phase3_0270.ActualBorn,`Phase3_0270.ActualReturns,`Phase3_0270.AffineLimit,`Phase3_0270.Anchor,`Phase3_0270.ArmSignal,`Phase3_0270.AtomTests,`Phase3_0270.Band,`Phase3_0270.Barrier,`Phase3_0270.BaselineScale,`Phase3_0270.BornAction,`Phase3_0270.BornApprox,`Phase3_0270.BornBoth,`Phase3_0270.BornClock,`Phase3_0270.BornCompression,`Phase3_0270.BornConclusion,`Phase3_0270.BornDistance,`Phase3_0270.BornEffect,`Phase3_0270.BornEscape,`Phase3_0270.BornFamily,`Phase3_0270.BornLimit,`Phase3_0270.BornNest,`Phase3_0270.BornProbe,`Phase3_0270.BornReadout,`Phase3_0270.BornRefinement,`Phase3_0270.BornStrong,`Phase3_0270.BornTail,`Phase3_0270.BornTerminal,`Phase3_0270.BornWeak,`Phase3_0270.BornWindow,`Phase3_0270.BoxStep,`Phase3_0270.Calibration,`Phase3_0270.Carry,`Phase3_0270.ContactDynamics,`Phase3_0270.ContactLimit,`Phase3_0270.ContactMerge,`Phase3_0270.Contacts,`Phase3_0270.Detector,`Phase3_0270.DiagonalInlet,`Phase3_0270.Drift,`Phase3_0270.EarlyInlet,`Phase3_0270.EnclosingCut,`Phase3_0270.FixedBoth,`Phase3_0270.Forward,`Phase3_0270.GainLaw,`Phase3_0270.GainTest,`Phase3_0270.Instrument,`Phase3_0270.IntrinsicCounter,`Phase3_0270.JointReduction,`Phase3_0270.LagFloor,`Phase3_0270.Latency,`Phase3_0270.LocalApparatus,`Phase3_0270.LocalGate,`Phase3_0270.MinimalArm,`Phase3_0270.NativeEuler,`Phase3_0270.Noise,`Phase3_0270.NullPair,`Phase3_0270.ObservationBoundary,`Phase3_0270.Orientation,`Phase3_0270.PairTest,`Phase3_0270.ParityHit,`Phase3_0270.PhaseSeparation,`Phase3_0270.PortScale,`Phase3_0270.PortWindows,`Phase3_0270.Preload,`Phase3_0270.Primitive,`Phase3_0270.ProbeCut,`Phase3_0270.ProbeDark,`Phase3_0270.ProbeFinite,`Phase3_0270.ProbeWindow,`Phase3_0270.Prototype,`Phase3_0270.RateRecovery,`Phase3_0270.Readout,`Phase3_0270.ReducedDecision,`Phase3_0270.RegisterRigidity,`Phase3_0270.RestartTest,`Phase3_0270.ReturnLaw,`Phase3_0270.ReturnStep,`Phase3_0270.Rigidity,`Phase3_0270.RunningMeter,`Phase3_0270.SeedBounds,`Phase3_0270.SeparateCells,`Phase3_0270.Settlement,`Phase3_0270.SingleArm,`Phase3_0270.Stability,`Phase3_0270.Stereo,`Phase3_0270.SyncOmega,`Phase3_0270.SyncRegister,`Phase3_0270.TailCounts,`Phase3_0270.TargetInlet,`Phase3_0270.Thinning,`Phase3_0270.Threshold,`Phase3_0270.TinyBounds,`Phase3_0270.Trajectory,`Phase3_0270.WarmStart]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if new.contains md then
        let ax ← Lean.collectAxioms n
        let k := if ci matches .thmInfo _ then "theorem" else "other"
        let i := if n.isInternalDetail then "internal" else "public"
        let ok := if ax.all (fun a => a == `propext || a == `Quot.sound) then "ok" else "BAD"
        out := out.push s!"{ok}\t{md}\t{n}\t{k}\t{i}\t{ax.toList}"
  for l in out.qsort (· < ·) do IO.println l
