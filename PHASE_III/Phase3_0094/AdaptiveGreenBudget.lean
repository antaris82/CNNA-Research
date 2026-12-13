import Phase3_0093.AdaptiveGreenBlock
import Rootless_Global.G359ProjectiveCylinderPairing

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open PolyId

def p3crCellSquare {q : TreeN} (w : Word (Child q)) : QStar :=
  omegaSectorCylinderWeight q (Word.depth w) * omegaSectorCylinderWeight q (Word.depth w)

def p3crGreenBlockSquare (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (w : Word (Child q)) : QStar :=
  let n := Word.depth w
  let m := omegaSectorCylinderWeight q (TreeN.succ n)
  (m*m) * FinSum.sumC q (fun i => FinSum.sumC q (fun j =>
    (r182GreenDensity q hq (TreeN.succ n) (i::w) (j::w) + -r182GreenDensity q hq n w w) *
    (r182GreenDensity q hq (TreeN.succ n) (i::w) (j::w) + -r182GreenDensity q hq n w w)))

private def Q : PE := PE.var TreeN.zero
private def M : PE := PE.var TreeN.one
private theorem massCert :
    polyCheck ((M*M)*(Q*(Q*(Q + -PE.one))) + Q*(Q*(M*M))) (Q*((Q*M)*(Q*M))) = true := by decide +kernel

theorem p3cr_green_block_mass_balance (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (w : Word (Child q)) :
    p3crGreenBlockSquare q hq w + natCast q * FinSum.sumC q (fun c => p3crCellSquare (c::w)) =
      natCast q * p3crCellSquare w := by
  let n := Word.depth w
  let m := omegaSectorCylinderWeight q (TreeN.succ n)
  unfold p3crGreenBlockSquare
  dsimp only
  rw [p3cq_green_split_block_square q n hq w rfl]
  change (m*m)*(natCast q*(natCast q*(natCast q + -𝟙))) + natCast q *
    FinSum.sumC q (fun _ => m*m) = natCast q * (omegaSectorCylinderWeight q n * omegaSectorCylinderWeight q n)
  rw [LocalStar.sumC_const,← omegaSectorCylinderWeight_step q hq n]
  exact polyCheck_sound (lookup [natCast q,m]) massCert

def p3crAdaptiveCollision {q : TreeN} : {w : Word (Child q)} → OmegaCylinderDatum q w → QStar
  | _, .atom w _ => p3crCellSquare w
  | _, .split _ children => FinSum.sumC q (fun c => p3crAdaptiveCollision (children c))

def p3crAdaptiveGreenGain {q : TreeN} (hq : (𝟘 : QStar) < natCast q) :
    {w : Word (Child q)} → OmegaCylinderDatum q w → QStar
  | _, .atom _ _ => 𝟘
  | _, .split w children => p3crGreenBlockSquare q hq w + FinSum.sumC q (fun c => p3crAdaptiveGreenGain hq (children c))

theorem p3cr_adaptive_green_balance {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    {w : Word (Child q)} (T : OmegaCylinderDatum q w) :
    p3crAdaptiveGreenGain hq T + natCast q * p3crAdaptiveCollision T = natCast q * p3crCellSquare w := by
  induction T with
  | atom w a => change 𝟘 + natCast q * p3crCellSquare w = _; rw [zero_add]
  | split w children ih =>
    change (p3crGreenBlockSquare q hq w + FinSum.sumC q (fun c => p3crAdaptiveGreenGain hq (children c))) +
      natCast q * FinSum.sumC q (fun c => p3crAdaptiveCollision (children c)) = _
    rw [add_assoc,← FinSum.sumC_mul_left,← FinSum.sumC_add,FinSum.sumC_congr ih,FinSum.sumC_mul_left]
    exact p3cr_green_block_mass_balance q hq w

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3crCellSquare
#print axioms LocalStar.Rootless.p3crGreenBlockSquare
#print axioms LocalStar.Rootless.p3cr_green_block_mass_balance
#print axioms LocalStar.Rootless.p3crAdaptiveCollision
#print axioms LocalStar.Rootless.p3crAdaptiveGreenGain
#print axioms LocalStar.Rootless.p3cr_adaptive_green_balance
