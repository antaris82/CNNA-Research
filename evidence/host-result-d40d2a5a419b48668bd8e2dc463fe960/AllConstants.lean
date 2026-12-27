import Lean
import Phase3_0269.AdjacentBeat
import Phase3_0269.AdjacentOmega
import Phase3_0269.AdjacentWindow
import Phase3_0269.DarkBudgetComplete
import Phase3_0269.DarkCost
import Phase3_0269.DarkFeedback
import Phase3_0269.DarkFiniteFinish
import Phase3_0269.DarkFiniteWindow
import Phase3_0269.DarkGram
import Phase3_0269.DarkLimit
import Phase3_0269.DarkPath
import Phase3_0269.DarkTerminal
import Phase3_0269.DarkThreshold
import Phase3_0269.ExteriorChoice
import Phase3_0269.FiniteGain
import Phase3_0269.FixedDark
import Phase3_0269.FixedLimit
import Phase3_0269.FixedOmega
import Phase3_0269.HeldBudget
import Phase3_0269.HeldRefinement
import Phase3_0269.HeldTurns
import Phase3_0269.HistoryCarrier
import Phase3_0269.InletMotion
import Phase3_0269.MomentGap
import Phase3_0269.OmegaConsequences
import Phase3_0269.OmegaTransfer
import Phase3_0269.PulseComparison
import Phase3_0269.QuietDecisionLogic
import Phase3_0269.QuietHorizon
import Phase3_0269.QuietTerminal
import Phase3_0269.ReadBudget
import Phase3_0269.RealProtectedDecision
import Phase3_0269.ReducedScores
import Phase3_0269.SameEnergy
import Phase3_0269.SixArmBridge
import Phase3_0269.SixArmBudget
import Phase3_0269.SixArmDecision
import Phase3_0269.SixArmInput
import Phase3_0269.SixArmReadout
import Phase3_0269.SixArmStoredSynthesis
import Phase3_0269.SixArmWordLedger
import Phase3_0269.StreamSynthesis
import Phase3_0269.TerminalScale
import Phase3_0269.TruncatedScores
import Phase3_0269.TwoPulse
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let new : Array Name := #[`Phase3_0269.AdjacentBeat,`Phase3_0269.AdjacentOmega,`Phase3_0269.AdjacentWindow,`Phase3_0269.DarkBudgetComplete,`Phase3_0269.DarkCost,`Phase3_0269.DarkFeedback,`Phase3_0269.DarkFiniteFinish,`Phase3_0269.DarkFiniteWindow,`Phase3_0269.DarkGram,`Phase3_0269.DarkLimit,`Phase3_0269.DarkPath,`Phase3_0269.DarkTerminal,`Phase3_0269.DarkThreshold,`Phase3_0269.ExteriorChoice,`Phase3_0269.FiniteGain,`Phase3_0269.FixedDark,`Phase3_0269.FixedLimit,`Phase3_0269.FixedOmega,`Phase3_0269.HeldBudget,`Phase3_0269.HeldRefinement,`Phase3_0269.HeldTurns,`Phase3_0269.HistoryCarrier,`Phase3_0269.InletMotion,`Phase3_0269.MomentGap,`Phase3_0269.OmegaConsequences,`Phase3_0269.OmegaTransfer,`Phase3_0269.PulseComparison,`Phase3_0269.QuietDecisionLogic,`Phase3_0269.QuietHorizon,`Phase3_0269.QuietTerminal,`Phase3_0269.ReadBudget,`Phase3_0269.RealProtectedDecision,`Phase3_0269.ReducedScores,`Phase3_0269.SameEnergy,`Phase3_0269.SixArmBridge,`Phase3_0269.SixArmBudget,`Phase3_0269.SixArmDecision,`Phase3_0269.SixArmInput,`Phase3_0269.SixArmReadout,`Phase3_0269.SixArmStoredSynthesis,`Phase3_0269.SixArmWordLedger,`Phase3_0269.StreamSynthesis,`Phase3_0269.TerminalScale,`Phase3_0269.TruncatedScores,`Phase3_0269.TwoPulse]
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
