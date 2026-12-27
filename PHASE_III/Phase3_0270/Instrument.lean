import Phase3_0270.Readout
import Phase3_0270.Contacts
import Phase3_0270.LagFloor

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

open CNNA.PaperFOutletLimit

def coincidenceRead (p : N) (q : C) (g : GateLedger.Gate) : Prop :=
  VisibleGate p false (journey p q o) (journey p q g.a) g.earlyA g.lateA ∧
  VisibleGate p true (journey p q o) (journey p q g.b) g.earlyB g.lateB

def Instrument (p : N) (q : C) (n : TreeN) : Prop :=
  Trace p q n ∧ ContactTrace p q n ∧
  (∀ g : GateLedger.Gate, L g.a (s n) → L g.b (s n) →
    (coincidenceRead p q g ↔ GateLedger.signals g = true) ∧
    (g.a = g.b → ¬coincidenceRead p q g)) ∧
  (∀ k, L (s k) n → (shiftedPair k = u ↔ fires p q false (s (s k)) ∧ fires p q true (s k))) ∧
  ∀ k a b, NullPair.pair p q k a =
    ((ffDRPRecordGain apparatus u + ffDRPRecordGain apparatus u)*deposit false (turn q k),
     (ffDRPRecordGain apparatus u + ffDRPRecordGain apparatus u)*deposit true (turn q k)) ∧
    NullPair.rate p q k a =
      RateRecovery.infer (NullPair.pair p q k a) (NullPair.pair p q (s k) b).2 ∧
    ¬∃ r, ResponseCone.boost r (NullPair.rate p q k a,NullPair.rate p q k a) =
      NullPair.pair p q k a ∧
      ResponseCone.boost r (NullPair.rate p q (s k) b,NullPair.rate p q (s k) b) =
      NullPair.pair p q (s k) b

theorem assembled (p : N) (q : C) (n : TreeN) (ht : Trace p q n)
    (hc : ContactTrace p q n) : Instrument p q n := by
  refine ⟨ht,hc,?_,fun k hk => delayed_value p q n k ht hk,fun k a b =>
    ⟨NullPair.deposits p q k a,(RateRecovery.infer_ok p q k a b).symm,
      NullPair.no_common_boost p q k a b ht.1⟩⟩
  intro g ha hb
  have he : coincidenceRead p q g ↔ GateLedger.signals g = true := by
    rw [coincidenceRead,GateLedger.signals,Bool.and_eq_true]
    exact and_congr (visible_gate_iff p q n hc _ ha false _ _) (visible_gate_iff p q n hc _ hb true _ _)
  refine ⟨he,?_⟩
  intro hs hf
  have hx := he.mp hf
  rw [GateLedger.same_block apparatus.out g hs] at hx
  cases hx

theorem long_instrument (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → Instrument p (launch p w j) n := by
  obtain ⟨K,hK⟩ := all_contacts_stable p w hw n
  exact ⟨K,fun j hj => assembled p _ n (hK j hj).1
    (contact_trace p _ n (hK j hj).1 (hK j hj).2)⟩

theorem cubic_instrument (p : N) (n : TreeN) :
    ∃ K, ∀ j, L K j → Instrument p (launch p cubicWindow j) n :=
  long_instrument p cubicWindow cubic_long_window n

end CNNA.PaperEPrototype
