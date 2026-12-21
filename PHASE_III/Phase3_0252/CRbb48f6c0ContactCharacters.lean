import Phase3_0252.CRbb48f6c0EndpointTransport
import Phase3_0252.CRbb48f6c0LoopCharacters

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.LoopCharacters

namespace CNNA.ContactCharacters

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "ι" => r173RotationInv
local notation "ρ" => r173RotationNorm
local notation "Z" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def dot (v w : C) : F := v.1*w.1 + v.2*w.2
def split (z : Plane) := ρ (channels z).2 + -(ρ (channels z).1)
def mixed (z : Plane) := (channels z).1 ≠ Z ∧ (channels z).2 ≠ Z

theorem difference (v w : C) :
    split (v,w) = (𝟙+𝟙)*((𝟙+𝟙)*wedge v w) := by
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let t := PE.var (s (s (s o)))
    have he := polyCheck_sound (lookup [v.1,v.2,w.1,w.2,(𝟙 : F)]) (show polyCheck
        ((x+t)*(x+t)+(u+ -y)*(u+ -y)+ -((x+ -t)*(x+ -t)+(u+y)*(u+y)))
        (((x*t+ -(y*u))+(x*t+ -(y*u)))+((x*t+ -(y*u))+(x*t+ -(y*u)))) = true from by decide +kernel)
    rw [right_distrib,one_mul,right_distrib,one_mul]
    exact he

theorem pure_perp (v w : C) (h : (channels (v,w)).1 = Z ∨ (channels (v,w)).2 = Z) :
    dot v w = 𝟘 := by
    unfold dot
    rcases h with h | h
    · have h₁ : v.1 + -w.2 = 𝟘 := congrArg Prod.fst h
      have h₂ : w.1 + v.2 = 𝟘 := congrArg Prod.snd h
      rw [CRing.add_eq_zero_iff_eq_neg h₁,neg_neg,CRing.add_eq_zero_iff_eq_neg h₂,
          mul_neg,mul_comm,neg_add_cancel]
    · have h₁ : v.1 + w.2 = 𝟘 := congrArg Prod.fst h
      have h₂ : w.1 + -v.2 = 𝟘 := congrArg Prod.snd h
      rw [CRing.add_eq_zero_iff_eq_neg h₁,CRing.add_eq_zero_iff_eq_neg h₂,
          neg_neg,neg_mul,mul_comm,neg_add_cancel]

theorem mixed_of_dot (v w : C) (h : 𝟘 < dot v w) : mixed (v,w) := by
    have hn (he : dot v w = 𝟘) : False := TreeR.lt_irrefl _ (he ▸ h)
    exact ⟨fun h₁ => hn (pure_perp _ _ (Or.inl h₁)),fun h₂ => hn (pure_perp _ _ (Or.inr h₂))⟩

theorem disjoint (p v : N) (k : TreeN) (M : r173Marking k) :
    ∃ (A B : V p) (H G : R165Endo p) (q r : C),
      r170OrthonormalFrame p A B ∧
      (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v k M U) ∧
      r173Holonomy p v k M H ∧ r173Holonomy p v k M G ∧
      Implements p A B H q ∧ Implements p A B G r ∧
      ∀ z : Plane, mixed z → ∀ u w : C, ¬ (rotate q z = times u z ∧ rotate r z = times w z) := by
    obtain ⟨A,B,H,G,q,r,hF,hm,hH,hG,_,_,hp,hr,_,_,_,hd⟩ := distinguished_characters p v k M
    exact ⟨A,B,H,G,q,r,hF,hm,hH,hG,hp,hr,fun z hz u w h =>
        no_mixed_common_eigen q r u w z hd h.1 h.2 hz⟩

variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "T" => run p c b
local notation "R" => run p (swap c) b
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def samples (z : V p) : Plane := (atOut p c z (s o),atOut p c z o)

theorem measured (z : V p) :
    split (samples p c z) = (𝟙+𝟙)*((𝟙+𝟙)*area p c z) := difference _ _

theorem acute :
    let x := q
    let y := q*(a*a)
    𝟘 < dot (x,a*x) (a*y,y) ∧ 𝟘 < dot (a*x,x) (y,a*y) := by
    intro x y
    have h₁ := PaperFNativeSampling.native_outlet_amplitude_pos b
    have h₂ : 𝟘 < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h₃ : 𝟘 < x*y := by
        unfold x y
        rw [← mul_assoc]
        exact TreeR.mul_pos h₂ (TreeR.mul_pos h₁ h₁)
    have h₄ : 𝟘 < a*x*y := by
        rw [mul_assoc]
        exact TreeR.mul_pos h₁ h₃
    have h₅ : 𝟘 < x*(a*y) := by
        rw [mul_left_comm]
        exact TreeR.mul_pos h₁ h₃
    exact ⟨r177Positive_add _ _ h₅ h₄,r177Positive_add _ _ h₄ h₅⟩

theorem neither_pure :
    mixed (samples p c (R (T U))) ∧ mixed (samples p c (T (R U))) := by
    obtain ⟨hx,hy,hu,hv,_⟩ := switched_pair p c b U (bank_clean p c) (bank_empty p c)
    rw [cl104_gUU,mul_one] at hx hy hu hv
    unfold samples
    rw [hx,hy,hu,hv]
    exact ⟨mixed_of_dot _ _ (acute b).1,mixed_of_dot _ _ (acute b).2⟩

theorem imbalance :
    𝟘 < split (samples p c (R (T U))) ∧
    split (samples p c (T (R U))) = -split (samples p c (R (T U))) := by
    have ht : (𝟘 : F) < 𝟙+𝟙 := r177Positive_add _ _ zero_lt_one zero_lt_one
    obtain ⟨_,hp,he,_⟩ := switched_bank p c b
    rw [measured,measured,he,mul_neg,mul_neg]
    exact ⟨TreeR.mul_pos ht (TreeR.mul_pos ht hp),rfl⟩

theorem no_fixed_holonomies (v : N) (k : TreeN) (M : r173Marking k)
    (H G : R165Endo p) (hH : r173Holonomy p v k M H) (hG : r173Holonomy p v k M G)
    (z : V p) (hz : r173MarkingMember p v k M z) (readout : V p → F) :
    ¬ (readout (G (H z)) = area p c (R (T U)) ∧ readout (H (G z)) = area p c (T (R U))) := by
    rintro ⟨h₁,h₂⟩
    rw [run2B04_holonomies_commute_on_members p v k M G H hG hH z hz,h₂] at h₁
    obtain ⟨_,hp,he,_⟩ := switched_bank p c b
    have hn : area p c (R (T U)) ≠ 𝟘 := fun h => TreeR.lt_irrefl _ (h ▸ hp)
    apply SourceRecordBirth.doubled_ne _ hn
    exact (congrArg (fun x => x + area p c (R (T U))) (h₁.symm.trans he)).trans (neg_add_cancel _)

end CNNA.ContactCharacters
