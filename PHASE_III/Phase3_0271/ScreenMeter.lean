import Phase3_0271.ScreenLag

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NullScreen CNNA.PaperETemporal CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEScreen

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "C" => r173RotationCoord
local notation "A" => Cliff.addV4
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "G" => ffDRPRecordGain apparatus TreeN.one
local notation "N" => OmegaNode o
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def arm (L : Lorentz) (i : Bool) (x : V) :=
  H*metric x (L.run (if i then ray else NullScreen.opposite))

theorem arm_extract (L : Lorentz) (i : Bool) (x : V) :
    arm L i (L.run x) = sample i (extractPair x) := by
  rw [arm,L.preserve,formula]
  cases i <;> simp only [sample,extractPair,ray,NullScreen.opposite,mul_one,mul_neg,neg_neg,
    mul_zero,neg_zero,add_zero,ite_false,ite_true,Bool.false_eq_true]

theorem arm_add (L : Lorentz) (i : Bool) (x y : V) :
    arm L i (L.run (A x y)) = arm L i (L.run x) + arm L i (L.run y) := by
  rw [arm,arm,arm,L.add,additive,left_distrib]

variable (p : N) (q : C) (L : Lorentz) (i : Bool) (age : TreeN → TreeN)

theorem arm_register (k n : TreeN) :
    arm L i (L.run (reading p q k n)) = (G+G)*deposit i (turn q k) := by
  rw [arm_extract,reading,extract_stokes,NullPair.deposits]
  cases i <;> rfl

def window (n : TreeN) := segment (chain p q o age) n

theorem arm_meter (n : TreeN) :
    arm L i (L.run (window p q age n)) = (G+G)*acc i q n := by
  induction n with
  | nil =>
    rw [arm_extract]
    change sample i (extractPair (⟨𝟘,𝟘,𝟘,𝟘⟩ : V)) = (G+G)*𝟘
    cases i <;> simp only [sample,extractPair,neg_zero,add_zero,mul_zero,
      ite_false,ite_true,Bool.false_eq_true]
  | cons a n ih =>
    cases a
    change arm L i (L.run (A (window p q age n) (reading p q n (age n)))) =
      (G+G)*(acc i q n + deposit i (turn q n))
    rw [arm_add,ih,arm_register,left_distrib]

theorem clock_decomposition (n : TreeN) :
    let e := SyncOmega.timing p (journey p q o) (journey p q n)
    let X := window p q age n
    ∃ b t : TreeN, Tick e b ∧ X.y1 = (num t+e)*(total q+total q) ∧
      ∀ j, arm L j (L.run X) = (G+G)*(num t*capacity q + offsetRead p q j n) := by
  obtain ⟨b,t,ht,h,_⟩ := parity_step n
  dsimp only
  rw [clock]
  refine ⟨b,t,ht,?_,fun j => ?_⟩
  · rw [window,(chain_total p q o age n).1,← h,halfMeasure,mul_assoc,half_cancel]
  · rw [arm_meter,split_meter p j q n t h]

theorem scaled_gate {price weight r : F} {m : TreeN}
    (h : LocalGate.Spec price weight m r) :
    LocalGate.Spec ((G+G)*price) ((G+G)*weight) m ((G+G)*r) := by
  have hp := CNNA.Elastic.sum_pos site_gain.2 site_gain.2
  refine ⟨?_,?_,TreeR.mul_lt_mul_of_pos_left hp h.2.2⟩
  · rw [mul_left_comm,← left_distrib,h.1]
  · have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) h.2.1
    rwa [mul_zero] at hh

theorem gate_readout (n m : TreeN) (r : F)
    (h : LocalGate.Spec (capacity q) (acc i q n) m r) :
    LocalGate.Spec (total q) (arm L i (L.run (window p q age n))) m ((G+G)*r) := by
  rw [arm_meter]
  exact scaled_gate h

theorem gate_unique (hp : 𝟘 < capacity q) (n m j : TreeN) (r e : F)
    (h : LocalGate.Spec (capacity q) (acc i q n) m r)
    (h' : LocalGate.Spec (total q) (arm L i (L.run (window p q age n))) j e) :
    j = m ∧ e = (G+G)*r :=
  LocalGate.unique (total_pos q hp) h' (gate_readout p q L i age n m r h)

end CNNA.PaperEScreen
