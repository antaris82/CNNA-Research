import Phase3_0270.Primitive
import Phase3_0270.SyncOmega
import Phase3_0270.LocalGate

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

open ParityHit SyncOmega LocalGate

def journey (p : N) (q : C) := runPort p q.1 q.2
def recover (p : N) (x : V p) := extract p (strip p x)
def visible (p : N) (i : Bool) (x y : V p) :=
  timing p x y * capacity (recover p x) + increment i (recover p x) (recover p y)
def offsetRead (p : N) (q : C) (i : Bool) (k : TreeN) :=
  visible p i (journey p q o) (journey p q k)

theorem read_journey (p : N) (q : C) (n : TreeN) :
    recover p (journey p q n) = turn q n := by
  rw [recover,journey,strip_eq,SyncOmega.pure,free p q,extract_port]

theorem clock (p : N) (q : C) (n : TreeN) :
    timing p (journey p q o) (journey p q n) = phase n := timing_run p q.1 q.2 o n

theorem offset_eq (p : N) (q : C) (i : Bool) (n : TreeN) :
    offsetRead p q i n = phase n * capacity q + increment i q (turn q n) := by
  rw [offsetRead,visible,clock,read_journey,read_journey,turn_zero]

def Tick (e : F) (b : TreeN) : Prop := (e = 𝟘 ∧ b = o) ∨ (e = H ∧ b = u)

theorem parity_step (n : TreeN) :
    ∃ b t : TreeN, Tick (phase n) b ∧ halfMeasure n = num t + phase n ∧
      halfMeasure (s n) = num (t+b) + phase (s n) := by
  obtain ⟨t,ht⟩ := (canonical n).2
  have hh : halfMeasure n = num t + phase n := ht
  have ha : prepared anchor := Or.inl rfl
  rcases states sequence_follows n with hx|hx
  · refine ⟨o,t,Or.inl ⟨?_,rfl⟩,hh,?_⟩
    · rw [phase,hx,same ha]
    · rw [half_next,hh,TreeN.add_zero,phase,phase,exchange sequence_follows,hx,same ha,
        different ha,add_zero]
  · refine ⟨u,t,Or.inr ⟨?_,rfl⟩,hh,?_⟩
    · rw [phase,hx,different ha]
    · rw [half_next,hh,TreeR.natR_add,TreeR.natR_one,phase,phase,exchange sequence_follows,
        hx,different ha,show flip (flip anchor) = anchor from rfl,same ha,add_zero,add_assoc,
        c109_half_double]

theorem split_meter (p : N) (i : Bool) (q : C) (n t : TreeN)
    (ht : halfMeasure n = num t + phase n) :
    acc i q n = num t * capacity q + offsetRead p q i n := by
  rw [endpoints,ht,right_distrib,offset_eq,add_assoc]

theorem fit_exists (p : N) (i : Bool) (q : C) (n m : TreeN) (r : F)
    (ha : Spec (capacity q) (acc i q n) m r) :
    ∃ l h, Fits (capacity q) (offsetRead p q i n) l h := by
  obtain ⟨b,t,_,ht,_⟩ := parity_step n
  refine ⟨t,m,?_⟩
  rw [Fits,add_comm (offsetRead p q i n),← split_meter p i q n t ht,← ha.1,add_right_comm,add_neg_cancel,zero_add]
  exact ha.2

def Local (p : N) (i : Bool) (q : C) (n m m' : TreeN) : Prop :=
  ∃ b, Tick (timing p (journey p q o) (journey p q n)) b ∧
    (∃ l h, Fits (capacity q) (offsetRead p q i n) l h) ∧
    (∃ l h, Fits (capacity q) (offsetRead p q i (s n)) l h) ∧
    (m'=m ∨ m'=m+u) ∧
    ∀ l h l' h', Fits (capacity q) (offsetRead p q i n) l h →
      Fits (capacity q) (offsetRead p q i (s n)) l' h' →
      (m'=m ↔ b+h'+l=h+l') ∧ (m'=m+u ↔ b+h'+l=h+l'+u)

theorem read_event (p : N) (i : Bool) (q : C) (n m m' : TreeN) (r r' : F)
    (hp : 𝟘 < capacity q) (ha : Spec (capacity q) (acc i q n) m r)
    (hb : Spec (capacity q) (acc i q (s n)) m' r') : Local p i q n m m' := by
  obtain ⟨b,t,hb',ht,hs⟩ := parity_step n
  rw [Local,clock]
  refine ⟨b,hb',fit_exists p i q n m r ha,fit_exists p i q (s n) m' r' hb,
    increments hp rfl (bounds i q n) ha hb,?_⟩
  intro l h l' h' hx hy
  have g := gate hp rfl (bounds i q n) ha hb (split_meter p i q n t ht)
    (split_meter p i q (s n) (t+b) hs) hx hy
  exact ⟨g.2.2.1,g.2.2.2.1⟩

end CNNA.PaperEPrototype
