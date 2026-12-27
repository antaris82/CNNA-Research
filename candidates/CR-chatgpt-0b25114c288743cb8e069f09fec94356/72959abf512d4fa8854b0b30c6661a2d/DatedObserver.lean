import TwoReductions
import Phase3_0267.RegisterDuration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open ResponseCone MemoryDuration

def anchored (x : H) (b : Bool) (L : Boost) (v : F) (q : NullPair) : Prop :=
    ∃ i, mark p (slice p x b) b i ∧ q = boost L (stamp v i)

theorem anchored_iff (k n : TreeN) (b : Bool) (L : Boost) (v : F) (q : NullPair) :
    anchored p (world p k n) b L v q ↔ q = boost L (stamp v n) := by
    constructor
    · rintro ⟨i,h,r⟩
      rw [(internal_address p _ _ _ _).mp h] at r
      exact r
    · exact fun h => ⟨n,(internal_address p k n n b).mpr rfl,h⟩

theorem actual_date (k n : TreeN) (b : Bool) (L : Boost) (v : F) (q : NullPair)
    (h : anchored p (world p k n) b L v q) :
    Dated p g (world p k n) L v q := by
    have hg : ffDRPRecordGain g u ≠ 𝟘 := by
        intro e
        have hn : (𝟘 : F) < ffDRPRecordGain g u := site_gain.2
        rw [e] at hn
        exact TreeR.lt_irrefl _ hn
    exact (RegisterDuration.nonzero_dates p g u rfl (TreeN.zero_le u) hg (lobe k) (otherLobe k)
        (fun a => (lit k).1 a.1) n L v q).mpr (Or.inl ((anchored_iff p k n b L v q).mp h))

theorem common_interval (k n t : TreeN) (b d : Bool) (L : Boost) (v : F) (q r : NullPair)
    (h : anchored p (world p k n) b L v q) (e : anchored p (W (world p k n) t) d L v r) :
    Dated p g (world p k n) L v q ∧ Dated p g (W (world p k n) t) L v r ∧
        interval q r = elapsed v t * elapsed v t := by
    rw [continues,TreeN.add_comm t n] at e ⊢
    refine ⟨actual_date p _ _ _ _ _ _ h,actual_date p _ _ _ _ _ _ e,?_⟩
    rw [(anchored_iff p _ _ _ _ _ _).mp h,(anchored_iff p _ _ _ _ _ _).mp e,
        RegisterDuration.lag_interval]

theorem finite_blind (k n m r : TreeN) (hn : TreeN.PathLT r n) (hm : TreeN.PathLT r m) :
    (∀ b, E (slice p (world p k n) b) = E (slice p (world p k m) b)) ∧
    ∀ b j, TreeN.PathLE j r → D (world p k n) b j = D (world p k m) b j := by
    constructor
    · intro b
      have h (t : TreeN) : E (slice p (world p k t) b) = E (slice p (world p k o) b) := by
        have e := slice_continues p k o t b
        rw [TreeN.add_zero] at e
        rw [← e,ff_drp_protected_rounds_energy p g rfl]
      exact (h n).trans (h m).symm
    · intro b j hj
      have h (a : TreeN) (ht : TreeN.PathLT r a) : D (world p k a) b j = 𝟘 := by
        have he := TreeN.lt_of_le_of_lt hj ht
        exact dark p k a j b (TreeN.ne_of_lt he) (TreeN.ne_of_lt (TreeN.lt_trans he (TreeN.lt_succ_self _)))
      exact (h n hn).trans (h m hm).symm

theorem no_fixed_decoder (k r : TreeN) (f : H → TreeN)
    (locality : ∀ x y, (∀ b, E (slice p x b) = E (slice p y b)) →
        (∀ b j, TreeN.PathLE j r → D x b j = D y b j) → f x = f y) :
    ¬ ∀ n, f (world p k n) = n := by
    intro h
    have e := finite_blind p k (s r) (s (s r)) r (TreeN.lt_succ_self _)
        (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
    have q := locality _ _ e.1 e.2
    rw [h,h] at q
    exact TreeN.ne_of_lt (TreeN.lt_succ_self _) q

end CNNA.JointTransport
