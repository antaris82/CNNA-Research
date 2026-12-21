import Phase3_0255.CR20b40093LoopDelay

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.LoopCharacters CNNA.PhasePackets CNNA.PortHolonomy
open CNNA.NullScreen CNNA.LoopDelay

namespace CNNA.ConeDelay

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "U" => r173RotationUnit
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)

def output (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray) (v : Plane) :=
    LoopScreenBridge.decode E (LoopScreenBridge.transfer L D E h (LoopScreenBridge.encode D v))

def observation (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (z : C) (d : Bool) (n : TreeN) :=
    contrast p (input p c z d n)
      (step p c b t weak (packet p c z (output L D E h (circular d)) o (s n)))

theorem computed (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (q : C) (he : ∀ v, output L D E h v = rotate q v) (z : C) (d : Bool) (n : TreeN) :
    observation p c b t weak L D E h z d n = signal p c b t weak q z d n := by
    have e : rotate q (circular d) = times (orient d q) (circular d) := by
        cases d
        · exact plus_eigen _ _ (circular_handed false)
        · exact minus_eigen _ _ (circular_handed true)
    unfold observation signal arm input
    rw [he,e,rotate_packet]

theorem oriented (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (hd : screenDet (frameChange L D E) = 𝟙) (z : C) (d : Bool) (n : TreeN) :
    observation p c b t weak L D E h z d n =
      signal p c b t weak (column (frameChange L D E)) z d n := by
    apply computed
    intro v
    rw [output,LoopScreenBridge.oriented_transfer L D E h hd,LoopScreenBridge.decode_encode]

def family (D E : Lorentz) (q : C) (hq : U q) (u z : C) (d : Bool) (n : TreeN) :=
    observation p c b t weak (LoopScreenBridge.realization q hq u D E)
        D E (LoopScreenBridge.realization_ray q hq u D E) z d n

theorem independent (D E : Lorentz) (q : C) (hq : U q) (u z : C) (d : Bool) (n : TreeN) :
    family p c b t weak D E q hq u z d n = signal p c b t weak q z d n := by
    unfold family
    apply computed
    intro v
    rw [output,LoopScreenBridge.realization_transfer,LoopScreenBridge.decode_encode]

def realizes (k l : R175Coordinates) :=
    ∃ D E : Lorentz, D.run ray = k ∧ E.run ray = l ∧
        ∀ q hq u z d n, family p c b t weak D E q hq u z d n = signal p c b t weak q z d n

theorem all_rays (k l : R175Coordinates) (hk : metric k k = 𝟘) (hl : metric l l = 𝟘)
    (hk' : 𝟘 < k.y1) (hl' : 𝟘 < l.y1) : realizes p c b t weak k l := by
    obtain ⟨D,hd⟩ := reaches k hk hk'
    obtain ⟨E,he⟩ := reaches l hl hl'
    exact ⟨D,E,hd,he,independent p c b t weak D E⟩

def along (a : K) : R175Coordinates := ⟨a,a,𝟘,𝟘⟩

theorem all_scales (a : K) (ha : 𝟘 < a) : realizes p c b t weak ray (along a) := by
    apply all_rays p c b t weak ray _ ray_null _ zero_lt_one ha
    rw [formula]
    simp only [along,zero_mul,neg_zero,add_zero,add_neg_cancel]

abbrev Record := (q : C) → U q → C → C → Bool → TreeN → K

theorem no_energy_decoder (read : Record → K) :
    ¬ (∀ (E : Lorentz), 𝟘 < (E.run ray).y1 →
      read (family p c b t weak E E) = (E.run ray).y1) := by
    intro ok
    have h (a : K) (ha : 𝟘 < a) :
        read (fun q _ _ z d n => signal p c b t weak q z d n) = a := by
      obtain ⟨_,E,_,he,_⟩ := all_scales p c b t weak a ha
      have ee : family p c b t weak E E = fun q _ _ z d n => signal p c b t weak q z d n := by
        funext q hq u z d n
        exact independent p c b t weak E E q hq u z d n
      rw [← ee,ok E,he]
      · rfl
      · rw [he]
        exact ha
    have hlt : (𝟙 : K) < 𝟙+𝟙 := by
      have h' := TreeR.add_lt_add_right (𝟙 : K) zero_lt_one
      rw [zero_add] at h'
      exact h'
    have hc := (h 𝟙 zero_lt_one).symm.trans (h _ (TreeR.lt_trans zero_lt_one hlt))
    rw [← hc] at hlt
    exact TreeR.lt_irrefl _ hlt

end CNNA.ConeDelay
