import Phase3_0270.Detector
import Phase3_0270.Orientation
import Phase3_0270.NullPair
import Phase3_0270.SyncRegister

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

open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit

def Exclusive (p : N) (q : C) (k : TreeN) : Prop :=
  (fires p q false k ∧ ¬fires p q true k) ∨ (¬fires p q false k ∧ fires p q true k)

def Trace (p : N) (q : C) (n : TreeN) : Prop :=
  𝟘 < capacity q ∧ (∀ i, ¬fires p q i o) ∧
  ∀ k, L k n → Exclusive p q (s k) ∧ ∀ i,
    (fires p q i (s k) ↔ pulse (feed i) k = u) ∧
    Stable q i (s k) ∧ Stable q i (s (s k)) ∧
    (∀ m r, LocalGate.Spec (capacity q) (acc i q (s (s k))) m r →
      m = pick i (s (s k)) ∧ r = credit q i (s (s k)))

theorem trace_of_reliable (p : N) (q : C) (n : TreeN) (h : Reliable q (s n)) :
    Trace p q n := by
  refine ⟨h.1,fun i => initial_silence p q i h.1 (h.2 o (TreeN.zero_le _) i).1,?_⟩
  intro k hk
  have ha (i : Bool) := (h.2 k (TreeN.le_trans hk (TreeN.le_succ n)) i).1
  have hb (i : Bool) := (h.2 (s k) (TreeN.PathLE.succ_le _ _ hk) i).1
  have he (i : Bool) := pulse_iff p q i k h.1 (ha i) (hb i)
  refine ⟨?_,fun i => ⟨he i,ha i,hb i,fun _ _ hg => LocalGate.unique h.1 hg (hb i)⟩⟩
  have h0 : o ≠ u := fun h => nomatch h
  have hn {a : Bool} (hr : pulse (feed a) k = o) : ¬fires p q a (s k) :=
    fun ff => h0 (hr.symm.trans ((he a).mp ff))
  rcases pulse_pair apparatus.out k with hh|hh
  · exact Or.inl ⟨(he false).mpr hh.1,hn hh.2⟩
  · exact Or.inr ⟨hn hh.1,(he true).mpr hh.2⟩

theorem prototype (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → Trace p (launch p w j) n := by
  obtain ⟨K,hK⟩ := reliable_limit (launch_limit p w hw) (s n)
  exact ⟨K,fun j hj => trace_of_reliable p _ n (hK j hj)⟩

theorem cubic_prototype (p : N) (n : TreeN) :
    ∃ K, ∀ j, L K j → Trace p (launch p cubicWindow j) n :=
  prototype p cubicWindow cubic_long_window n

theorem limit_prototype (p : N) (n : TreeN) : Trace p ideal n := by
  have hh : tends (fun _ => ideal) ideal :=
    ⟨omegaRealConverges_constant _,omegaRealConverges_constant _⟩
  obtain ⟨K,hK⟩ := reliable_limit hh (s n)
  exact trace_of_reliable p _ n (hK K (TreeN.le_refl K))

theorem coincidence (p : N) (q : C) (n : TreeN) (h : Trace p q n)
    (k l : TreeN) (hk : L k n) (hl : L l n) :
    fires p q false (s k) ∧ fires p q true (s l) ↔
      pulse weight k = u ∧ pulse counterWeight l = u :=
  and_congr ((h.2.2 k hk).2 false).1 ((h.2.2 l hl).2 true).1

theorem delayed (p : N) (q : C) (k : TreeN)
    (h : Trace p q (s (s (s (s (s (s k))))))) :
    ∃ j, L k j ∧ L j (s (s (s (s (s k))))) ∧
      fires p q false (s (s j)) ∧ fires p q true (s j) := by
  obtain ⟨j,hk,hj,hb,ha⟩ := CNNA.Latency.switch_within_six true k
  refine ⟨j,hk,hj,?_⟩
  apply (coincidence p q _ h _ j (TreeN.PathLE.succ_le _ _ hj)
    (TreeN.le_trans hj (TreeN.le_succ _))).mpr
  exact ⟨ha,hb⟩

end CNNA.PaperEPrototype
