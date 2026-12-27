import Phase3_0270.ContactLimit
import Phase3_0270.RateRecovery

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

open LocalGate
local notation "R" => NullPair.pair
local notation "U" => omegaHaarCompletion_responseStep

theorem signal_form (p : N) (q : C) (i : Bool) (k : TreeN) :
    fires p q i k ↔ ∃ b l h l' h', Tick (ParityHit.phase k) b ∧ Small l h ∧ Small l' h' ∧
      Fits (capacity q) (offsetRead p q i k) l h ∧
      Fits (capacity q) (offsetRead p q i (s k)) l' h' ∧ b+h'+l=h+l'+u := by
  have hv : U p A B (journey p q k) = journey p q (s k) :=
    (omegaHaarCompletion_responseIterate_succ p A B k _).symm
  unfold fires Signal
  dsimp only
  rw [clock,read_journey,turn_zero,hv]
  rfl

theorem future {p p' : N} {q q' : C} {k k' n n' m m' : TreeN}
    (h : R p q k n = R p' q' k' n') (h' : R p q (s k) m = R p' q' (s k') m')
    (i : Bool) :
    potentialAt i (turn q (s k)) = potentialAt i (turn q' (s k')) := by
  have hr := (RateRecovery.identify h h').1
  have hv := NullPair.update p q k n m
  rw [h,hr,← NullPair.update p' q' k' n' m'] at hv
  have hw := NullPair.update p q (s k) m o
  rw [h',show NullPair.rate p q (s k) m = NullPair.rate p' q' (s k') m'
    from (Prod.mk.inj hv).2,← NullPair.update p' q' (s k') m' o] at hw
  exact (RateRecovery.identify h' (Prod.mk.inj hw).1).2.2 i

theorem identified_signal {p p' : N} {q q' : C} {k k' n n' m m' : TreeN}
    (h0 : R p q o n = R p' q' o n') (h1 : R p q u m = R p' q' u m')
    (h : R p q k n = R p' q' k' n') (h' : R p q (s k) m = R p' q' (s k') m')
    (hm : P p (SyncOmega.marker p) (journey p q k) =
      P p' (SyncOmega.marker p') (journey p' q' k'))
    (i : Bool) : fires p q i k ↔ fires p' q' i k' := by
  have hz := (RateRecovery.identify h0 h1).2.2 i
  rw [turn_zero,turn_zero] at hz
  have hr := (RateRecovery.identify h h').2
  have hs : SyncOmega.sign k = SyncOmega.sign k' := by
    rw [journey,journey,SyncOmega.signed_run,SyncOmega.signed_run] at hm
    exact hm
  have hn : SyncOmega.sign (s k) = SyncOmega.sign (s k') := congrArg Neg.neg hs
  rw [signal_form,signal_form,offset_eq,offset_eq,offset_eq,offset_eq,increment,increment,
    increment,increment,hz,hr.2 i,future h h' i,hr.1,
    ← SyncOmega.sign_phase k,← SyncOmega.sign_phase k',
    ← SyncOmega.sign_phase (s k),← SyncOmega.sign_phase (s k'),hs,hn]

end CNNA.PaperEPrototype
