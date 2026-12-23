import Rot13Readout

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 140000
set_option maxRecDepth 8192

/-- Three quadratic readings: both arms in block k and the second in k+1. -/
def triple (p : N) (q : C) (k n m : TreeN) :=
  (NullPair.pair p q k n, (NullPair.pair p q (s k) m).2)

def signedRay (v w : C) := v = w ∨ v = (-w.1,-w.2)

private theorem propagated (v w : C) (h : signedRay v w) (r : C) : signedRay (M r v) (M r w) := by
  rcases h with hh|hh
  · exact Or.inl (congrArg (M r) hh)
  right
  rw [hh]
  simp only [r173RotationMul,mul_neg,neg_neg,neg_add]

private theorem preserved {p p' : N} {q q' : C} {k k' : TreeN}
    (h : signedRay (turn q k) (turn q' k')) (n n' : TreeN) :
    NullPair.pair p q k n = NullPair.pair p' q' k' n' := by
  rw [(NullPair.coordinates p q k n).1,(NullPair.coordinates p' q' k' n').1]
  rcases h with he|he
  · rw [he]
  rw [he]
  simp only [neg_mul,mul_neg,neg_neg]

variable {p p' : N} {q q' : C} {k n m k' n' m' : TreeN}

/-- Nonzero amplitude is needed for the constructive choice of a relative sign. -/
theorem decode (hp : 𝟘 < D q) :
    triple p q k n m = triple p' q' k' n' m' ↔ signedRay (turn q k) (turn q' k') := by
  constructor
  · intro he
    obtain ⟨hb,ht⟩ := Prod.mk.inj he
    have hu := RateRecovery.rate_eq hb ht
    rw [(NullPair.coordinates p q k n).1,(NullPair.coordinates p' q' k' n').1] at hb
    rw [(NullPair.coordinates p q k n).2,(NullPair.coordinates p' q' k' n').2] at hu
    have clear {x y : F} (hh : G*x = G*y) : x = y :=
      TreeR.mul_left_cancel_of_apart (Or.inr site_gain.2) hh
    have hx := clear (Prod.mk.inj hb).1
    have hy := clear (Prod.mk.inj hb).2
    have hz := clear hu
    apply square_rays
    · rwa [turn_norm]
    · rw [r173RotationNorm,r173RotationNorm,hx,hy]
    · unfold r173RotationMul
      rw [mul_comm (turn q k).2 (turn q k).1,mul_comm (turn q' k').2 (turn q' k').1,hx,hy,hz]
  intro hh
  have hh' : signedRay (turn q (s k)) (turn q' (s k')) := by
    rw [turn_succ,turn_succ]
    exact propagated _ _ hh O
  have same := preserved (p := p) (p' := p') hh' m m'
  have same2 := congrArg Prod.snd same
  exact Prod.ext (preserved (p := p) (p' := p') hh n n') same2

theorem future (hp : 𝟘 < D q) (he : triple p q k n m = triple p' q' k' n' m') (j a b : TreeN) :
    NullPair.pair p q (k+j) a = NullPair.pair p' q' (k'+j) b := by
  apply preserved
  induction j with
  | nil =>
    change signedRay (turn q (k+o)) (turn q' (k'+o))
    rw [TreeN.add_zero,TreeN.add_zero]
    exact (decode hp).mp he
  | cons i j ih =>
    cases i
    change signedRay (turn q (k+s j)) (turn q' (k'+s j))
    rw [TreeN.add_succ,TreeN.add_succ,turn_succ,turn_succ]
    exact propagated _ _ ih O

end CNNA.PaperERotor
