import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports run)
open CNNA.EmissionBalance CNNA.PairedRadiation CNNA.WeightedPair CNNA.FeedbackLaw
open CNNA.MemoryGeometry CNNA.MemoryLaw CNNA.PortHolonomy CNNA.MovingSupport

namespace CNNA.RayTurn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "one" => r173RotationOne
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "U" => cl104U p c.g.first c.k
local notation "W" => spare p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "κ" => (t*(a+a))
local notation "σ" => (t*(q*q))
local notation "R" => BankPath.readBank p c
local notation "M" => MemoryGeometry.ray p c b t
local notation "F" => drive p c b t
local notation "E" => MovingFrame.embed p c b t false o
local notation "O" => write p c o

def image (u : C) (d : Bool) : V p := E (P u (R (M d)))

theorem read_embed (v : C) : R (E v) = v := by
    change (B p U (r169Frame p U W v.1 v.2),B p W (r169Frame p U W v.1 v.2)) = v
    simp only [r169Frame_pair_right,cl104_gUU,spare_bank,bank_spare,spare_unit,
        mul_zero,mul_one,zero_add,add_zero]

theorem embed_read (d : Bool) : E (R (M d)) = M d := by
    cases d
    · rw [BankPath.read_first]
      exact r169Frame_first p U W
    · rw [BankPath.read_second,DirectionWalk.increment]
      rfl

theorem bank_joint (ht : (𝟙+r)*t=𝟙) (v : C) (weak : Bool) :
    Joint p c b t weak (E v) := by
    intro L hL h
    have hc : A p (S p (-κ) (M false)) (M true) = S p σ W := by
        change A p (S p (-κ) U) (A p (S p κ U) (S p σ W)) = _
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            neg_mul,← add_assoc,neg_add_cancel,zero_add]
    have hs := hL.add _ _ (hL.scale (-κ) _ (h false)) (h true)
    rw [hc] at hs
    obtain ⟨k,hk⟩ := TreeR.exists_inv_of_apart (Or.inr (PaperFO6Seam.beta_square_positive b))
    have hi : (k*(𝟙+r))*σ=𝟙 := by
        rw [mul_assoc,← mul_assoc (𝟙+r),ht,one_mul,mul_comm k,hk]
    have hw := hL.scale (k*(𝟙+r)) _ hs
    rw [omegaHaarCompletion_scale_mul,hi,omegaHaarCompletion_scale_one] at hw
    exact hL.add _ _ (hL.scale v.1 _ (h false)) (hL.scale v.2 _ hw)

theorem image_joint (ht : (𝟙+r)*t=𝟙) (u : C) (weak d : Bool) :
    Joint p c b t weak (image p c b t u d) :=
    bank_joint p c b t ht _ weak

theorem advance (v : C) :
    F false (E v) = A p (S p r (E v)) (O (P (shape b false) v)) := by
    change F false (A p (S p v.1 U) (S p v.2 W)) =
        A p (S p r (A p (S p v.1 U) (S p v.2 W))) _
    rw [linear_add,linear_scale,linear_scale]
    change A p (S p v.1 (leak p c b (run p c b U)))
        (S p v.2 (leak p c b (run p c b W))) = _
    rw [leak_bank,bank_split,leak_spare]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have eq : P (shape b false) v = ((v.1 + -(v.2*a))*q,(v.1*a + v.2)*q) := by
        rw [r173Rotation_mul_comm]
        change (v.1*q + -(v.2*(a*q)),v.2*q + v.1*(a*q)) = _
        rw [right_distrib,right_distrib,neg_mul,mul_assoc,mul_assoc,add_comm (v.2*q)]
    rw [eq]
    simp only [write,shape,Bool.false_eq_true,ite_false,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right]
    exact blend b _ _ _ _ _ _

theorem shape_turn (ht : (𝟙+r)*t=𝟙) (u : C) (d : Bool) :
    P (shape b false) (P u (R (M d))) = P u (shape b d) := by
    have hh := BankPath.fresh_intertwine p c b t ht false d
    rw [BankPath.fresh p c b t ht] at hh
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (shape b false),r173Rotation_mul_assoc,← hh]

theorem straight (ht : (𝟙+r)*t=𝟙) (u : C) :
    RayLaw p c b t false u (image p c b t u) := by
    intro d
    unfold image
    rw [advance,shape_turn p c b t ht]
    rfl

theorem bank_forced (ht : (𝟙+r)*t=𝟙) (weak : Bool) (u : C) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f)
    (hm : ∀ d, MovingFrame.member p c b t weak o (f d)) (d : Bool) :
    f d = image p c b t u d := by
    obtain ⟨l,k,he⟩ := hm d
    obtain ⟨m,n,hh⟩ := hm (FeedbackLaw.follow weak d)
    have h₀ : f d = MovingFrame.embed p c b t weak o (l,k) := he
    have h₁ : atOut p c (f (FeedbackLaw.follow weak d)) o = (𝟘,𝟘) := by
        rw [hh]
        exact MovingFrame.silent p c b t weak o (m,n)
    have h₂ : atOut p c (F weak (f d)) o = P u (shape b d) := by
        rw [hf]
        have e₁ := congrArg Prod.fst h₁
        have e₂ := congrArg Prod.snd h₁
        unfold atOut at e₁ e₂
        dsimp only at e₁ e₂
        simp only [atOut,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            e₁,e₂,mul_zero,zero_add]
        exact read_write p c o _
    rw [h₀,MovingFrame.transport,MovingFrame.fresh,← shape_turn p c b t ht u d] at h₂
    have hn : shape b false ≠ (𝟘,𝟘) := fun e => cl104_beta_ne_zero b (congrArg Prod.fst e)
    change P (shape b false) (l,k) = _ at h₂
    rw [r173Rotation_mul_comm,r173Rotation_mul_comm (shape b false)] at h₂
    exact h₀.trans (congrArg E (LoopCharacters.cancel_sample _ _ _ hn h₂))

theorem alternating_rigid (ht : (𝟙+r)*t=𝟙) (u : C)
    (hf : RayLaw p c b t true u (image p c b t u)) : u = bar u := by
    have hh := hf false
    have htr (v : C) : E v = MovingFrame.embed p c b t true o v := by
        have hz (f : V p → V p) (x : V p) : cnnaMemory_iter p f o x = x := rfl
        simp only [MovingFrame.embed,hz]
    have hfol : FeedbackLaw.follow true false = true := rfl
    rw [hfol,image,image,htr _,MovingFrame.transport,BankPath.read_first,BankPath.read_second,DirectionWalk.increment] at hh
    have h₁ (v w : C) : R (A p (S p r (E v)) (O w)) = P (r,𝟘) v := by
        have h₀ := read_embed p c b t v
        have e₁ : B p U (E v) = v.1 := congrArg Prod.fst h₀
        have e₂ : B p W (E v) = v.2 := congrArg Prod.snd h₀
        simp only [BankPath.readBank,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,e₁,e₂,(bank_write p c o w).1,
            (bank_write p c o w).2,r173RotationMul,zero_mul,neg_zero,add_zero,zero_add]
    have h₂ := congrArg R hh
    rw [h₁,BankPath.readBank,MovingFrame.compressed p c b t true ht,MovingFrame.conjugates] at h₂
    have h₃ : MovingFrame.compression b t true one = (κ,σ) := by
        have hi : bar one = one := by
            simp only [r173RotationInv,r173RotationOne,neg_zero]
        simp only [MovingFrame.compression,ite_true,hi,r173Rotation_mul_one]
    rw [h₃] at h₂
    rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,r173Rotation_mul_comm (r,𝟘) (bar u),
        r173Rotation_mul_comm (r,𝟘) u] at h₂
    have h₄ : P u (P (r,𝟘) (κ,σ)) = P (bar u) (P (r,𝟘) (κ,σ)) := by
        rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc]
        exact h₂.symm
    apply LoopCharacters.cancel_sample _ _ _ _ h₄
    intro hz
    have hy : 𝟘*κ + r*σ = 𝟘 := congrArg Prod.snd hz
    rw [zero_mul,zero_add] at hy
    have hn : 𝟘 < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
    exact TreeR.mul_ne_zero' (r171Positive_ne_zero _ hn) (BankPath.sine_ne b t ht) hy

theorem real_law (ht : (𝟙+r)*t=𝟙) (weak : Bool) (u : C) (hu : u = bar u) :
    RayLaw p c b t weak u (image p c b t u) := by
    have hz : u.2 = 𝟘 := TimeDensity.double_zero _ (congrArg Prod.snd hu)
    have h₀ (v : C) : E (P u v) = S p u.1 (E v) := by
        change r169Frame p U W (P u v).1 (P u v).2 = S p u.1 (r169Frame p U W v.1 v.2)
        simp only [r169Frame,r173RotationMul,hz,zero_mul,neg_zero,add_zero,zero_add,
            omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]
    have h₁ (d : Bool) : image p c b t u d = S p u.1 (M d) := by
        rw [image,h₀,embed_read]
    intro d
    rw [h₁,h₁,linear_scale,on_ray p c b t ht]
    simp only [write,r173RotationMul,hz,zero_mul,neg_zero,add_zero,zero_add,
        omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]
    rw [mul_comm u.1 r]

theorem image_iff (ht : (𝟙+r)*t=𝟙) (weak : Bool) (u : C) :
    RayLaw p c b t weak u (image p c b t u) ↔ weak=false ∨ u=bar u := by
    constructor
    · intro hf
      cases weak
      · exact Or.inl rfl
      · exact Or.inr (alternating_rigid p c b t ht u hf)
    · rintro (rfl|hu)
      · exact straight p c b t ht u
      · exact real_law p c b t ht weak u hu

theorem classification (ht : (𝟙+r)*t=𝟙) (weak : Bool) (u : C) :
    (∃ f, RayLaw p c b t weak u f ∧ ∀ d, MovingFrame.member p c b t weak o (f d)) ↔
    weak=false ∨ u=bar u := by
    rw [← image_iff p c b t ht weak u]
    constructor
    · rintro ⟨f,hf,hm⟩ d
      have hh := hf d
      rw [bank_forced p c b t ht weak u f hf hm,bank_forced p c b t ht weak u f hf hm] at hh
      exact hh
    · intro hh
      exact ⟨_,hh,fun d => ⟨(P u (R (M d))).1,(P u (R (M d))).2,rfl⟩⟩

theorem image_pair (u : C) (hu : r173RotationUnit u) (d f : Bool) :
    B p (image p c b t u d) (image p c b t u f) = B p (M d) (M f) := by
    have hh (v w : C) : B p (E v) (E w) = v.1*w.1 + v.2*w.2 := by
        have h₀ := read_embed p c b t w
        have e₁ : B p U (E w) = w.1 := congrArg Prod.fst h₀
        have e₂ : B p W (E w) = w.2 := congrArg Prod.snd h₀
        change B p (r169Frame p U W v.1 v.2) (E w) = _
        rw [r169Frame_pair_left,e₁,e₂]
    unfold image
    rw [hh,unit_dot u hu,← hh,embed_read,embed_read]

theorem straight_forced (ht : (𝟙+r)*t=𝟙) (u : C) (f : Bool → V p)
    (hf : RayLaw p c b t false u f) (d : Bool) : f d = image p c b t u d :=
    ray_unique p c b t false ht u f _ hf (straight p c b t ht u) d

end CNNA.RayTurn
