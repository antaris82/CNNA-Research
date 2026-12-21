import Phase3_0253.CR5901637bMemoryHistory
import Phase3_0252.CRbb48f6c0FullSpectrum
import Phase3_0253.CR5901637bBankPath

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.MemoryGeometry CNNA.MemoryLaw CNNA.BankPath
open CNNA.WeightedPair CNNA.PaperFNativeSampling CNNA.FeedbackLaw CNNA.LoopCharacters

namespace CNNA.MemorySpectrum

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "a" => cl104A b
local notation "U" => cl104U p c.g.first c.k
local notation "M" => ray p c b t
local notation "D" => cl104Pow (a*a)
local notation "R" => evolve p c b t

def pulse (weak first : Bool) (k : TreeN) : C := atOut p c (R weak first (s k)) o

theorem pulse_eq (ht : (𝟙+a*a)*t = 𝟙) (weak first : Bool) (k : TreeN) :
    pulse p c b t weak first k = sample p c b (orders weak first) k :=
    observed p c b t ht weak first (s k) o

theorem pulse_shape (ht : (𝟙+a*a)*t = 𝟙) (weak first : Bool) (k : TreeN) :
    pulse p c b t weak first k = P (creal (D k)) (shape b (orders weak first k)) :=
    (pulse_eq p c b t ht weak first k).trans (sample_eq p c b _ k)

theorem read_evolve (ht : (𝟙+a*a)*t = 𝟙) (weak first : Bool) (k : TreeN) :
    readBank p c (R weak first k) =
        P (creal (D k)) (readBank p c (M (orders weak first k))) := by
    obtain ⟨hl,hr⟩ := MemoryLaw.disjoint p c b (orders weak first) k o
    rw [unrolled p c b t ht,creal,EndpointTransport.real_left]
    simp only [readBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hl,hr,add_zero]

theorem pulse_from_bank (ht : (𝟙+a*a)*t = 𝟙) (weak first : Bool) (k : TreeN) :
    pulse p c b t weak first k = P (shape b false) (readBank p c (R weak first k)) := by
    have hh := fresh_intertwine p c b t ht weak (orders weak first k)
    rw [fresh p c b t ht] at hh
    rw [pulse_shape p c b t ht,read_evolve p c b t ht,hh,
        ← r173Rotation_mul_assoc,r173Rotation_mul_comm (creal _),r173Rotation_mul_assoc]

def measured (z : C) (weak first : Bool) (n : TreeN) : Plane :=
    sumPlane (omegaChildPrefix n)
        (fun k => times (r240Powers z k) (pulse p c b t weak first k,czero))

theorem measured_eq (ht : (𝟙+a*a)*t = 𝟙) (z : C) (weak first : Bool) (n : TreeN) :
    measured p c b t z weak first n = transform p c b z (orders weak first) n := by
    have he := funext (pulse_eq p c b t ht weak first)
    rw [measured,he]
    rfl

def limitChannels (z : C) (weak first : Bool) (v : Plane) : Prop :=
    CConverges (fun n => (channels (measured p c b t z weak first n)).1) v.1 ∧
    CConverges (fun n => (channels (measured p c b t z weak first n)).2) v.2

theorem limit_iff (ht : (𝟙+a*a)*t = 𝟙) (z : C) (weak first : Bool) (v : Plane) :
    limitChannels p c b t z weak first v ↔ PairSpectrum.spectrum p c b z (orders weak first) v := by
    unfold limitChannels PairSpectrum.spectrum
    simp only [measured_eq p c b t ht]

theorem measured_mixed (ht : (𝟙+a*a)*t = 𝟙) (z : C) (hz : r173RotationUnit z)
    (weak first : Bool) :
    ∃ v, limitChannels p c b t z weak first v ∧ v.1 ≠ czero ∧ v.2 ≠ czero ∧
        ∀ w, limitChannels p c b t z weak first w → w = v := by
    have hf := witness p c b weak first U (bank_clean p c) (bank_empty p c) (bank_positive p c)
    obtain ⟨v,hv,hx,hy,hu⟩ := PairSpectrum.no_pure_spectrum p c b z hz weak _ hf
    exact ⟨v,(limit_iff p c b t ht z weak first v).mpr hv,hx,hy,
        fun w hw => hu w ((limit_iff p c b t ht z weak first w).mp hw)⟩

theorem act_injective (L R₀ : V p) (hF : r170OrthonormalFrame p L R₀)
    (x y : Plane) (he : act p L R₀ x = act p L R₀ y) : x = y := by
    have hn : (𝟙 : K) ≠ 𝟘 := r171Positive_ne_zero _ zero_lt_one
    have hi (u w : C) (h : r169Frame p L R₀ u.1 u.2 = r169Frame p L R₀ w.1 w.2) : u = w := by
        obtain ⟨e,f⟩ := r169Frame_injective p L R₀ 𝟙 𝟙 hn hn hF.1 hF.2.1 hF.2.2 _ _ _ _ h
        exact Prod.ext e f
    exact Prod.ext (hi _ _ (congrArg Prod.fst he)) (hi _ _ (congrArg Prod.snd he))

def eigen (L R₀ : V p) (H : R165Endo p) (u : C) (v : Plane) : Prop :=
    LoopCharacters.twice p H (act p L R₀ (restore v)) = act p L R₀ (times u (restore v))

theorem no_joint_eigen (ht : (𝟙+a*a)*t = 𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L R₀ : V p) (H G : R165Endo p) (u w : C),
    r170OrthonormalFrame p L R₀ ∧
    (∀ y, r171FrameMember p L R₀ y ↔ r173MarkingMember p v k m y) ∧
    r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
    Implements p L R₀ H u ∧ Implements p L R₀ G w ∧
    (u,w) ≠ (r173RotationInv u,r173RotationInv w) ∧
    ∀ z : C, r173RotationUnit z → ∀ weak first : Bool, ∀ x : Plane,
    limitChannels p c b t z weak first x →
    ∀ j l : C, ¬ (eigen p L R₀ H j x ∧ eigen p L R₀ G l x) := by
    obtain ⟨L,R₀,H,G,u,w,hF,hm,hH,hG,_,_,hU,hW,_,_,_,hd⟩ :=
        distinguished_characters p v k m
    refine ⟨L,R₀,H,G,u,w,hF,hm,hH,hG,hU,hW,hd,?_⟩
    intro z hz weak first x hx j l he
    obtain ⟨y,_,ha,hb,hu⟩ := measured_mixed p c b t ht z hz weak first
    have e₁ := act_injective p L R₀ hF _ _ ((hU (restore x)).symm.trans he.1)
    have e₂ := act_injective p L R₀ hF _ _ ((hW (restore x)).symm.trans he.2)
    apply no_mixed_common_eigen u w j l (restore x) hd e₁ e₂
    rw [channels_restore,hu x hx]
    exact ⟨ha,hb⟩

end CNNA.MemorySpectrum
