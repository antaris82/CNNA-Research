import Phase3_0214.CL111Pulled
import Phase3_0267.HiddenFeed

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.PortBridge CNNA.PaperEHidden

namespace CNNA.GeometricFeed

variable (p : OmegaNode TreeN.zero)
local notation "F" => TreeR QStar
local notation "u" => TreeN.one
local notation "G" => ffDRPRecordGain apparatus u
local notation "B" => omegaHaarCompletion_pair p
local notation "Z" => omegaHaarCompletion_zero p
local notation "f" => TreeN.succ (TreeN.succ TreeN.two)

def axis (t : F) (n : TreeN) (c : Bool) :=
    ffDRPPulledRecord p apparatus u n c (joined p t)

theorem measured (t : F) (n m : TreeN) :
    let l := axis p t n false
    let r := axis p t m true
    B l l = read p apparatus u (joined p t) (f+n) false ∧
    B r r = read p apparatus u (joined p t) (f+m) true ∧
    B l l + -B r r = quadruple (G*t) := by
    dsimp only
    have hl := (outputs p t n).1
    have hr := (outputs p t m).2
    have hd := later_balance p t n
    unfold balance at hd
    rw [hl,(outputs p t n).2] at hd
    rw [hl,hr]
    unfold axis
    rw [joined_source,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
        (ff_drp_pulled_axes_energy p apparatus rfl u (TreeN.zero_le u) _ _ n).1,
        (ff_drp_pulled_axes_energy p apparatus rfl u (TreeN.zero_le u) _ _ m).2]
    exact ⟨rfl,rfl,hd⟩

theorem observed_turn (t d : F) (n m : TreeN) :
    let x := joined p t
    let l := axis p t n false
    let r := axis p t m true
    let v := c111Contrast p d l r
    let a := read p apparatus u x (f+n) false
    let b := read p apparatus u x (f+m) true
    B x v = 𝟘 ∧ B l v = d*quadruple (G*t)*(a*b) ∧ B r v = -(d*quadruple (G*t)*(a*b)) := by
    dsimp only
    obtain ⟨hl,hr,hd⟩ := measured p t n m
    rw [← hl,← hr,← hd]
    unfold axis
    rw [joined_source]
    exact (c111_actual_pulled p apparatus rfl u (TreeN.zero_le u) _ _ d n m).2

theorem balanced_fixed (d : F) (n m : TreeN) :
    c111Contrast p d (axis p 𝟘 n false) (axis p 𝟘 m true) = Z := by
    apply c111_equal_fixed
    obtain ⟨hl,hr,_⟩ := measured p 𝟘 n m
    rw [hl,hr,(outputs p 𝟘 n).1,(outputs p 𝟘 m).2,neg_zero]

theorem active (t d : F) (n m : TreeN) (ht : 𝟘 < t) (hd : 𝟘 < d) (hu : 𝟘 < 𝟙 + -t) :
    let l := axis p t n false
    let r := axis p t m true
    𝟘 < B l (c111Contrast p d l r) := by
    have hg : 𝟘 < G := site_gain.2
    have he := TreeR.mul_pos hg ht
    have plus (x y : F) (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y := by
        have h := TreeR.add_lt_add_right y hx
        rw [zero_add] at h
        exact TreeR.lt_trans hy h
    have hf := plus _ _ he he
    have hq := plus _ _ hf hf
    have ha := plus _ _ TreeR.zero_lt_one ht
    dsimp only
    rw [(observed_turn p t d n m).2.1,(outputs p t n).1,(outputs p t m).2]
    exact TreeR.mul_pos (TreeR.mul_pos hd hq)
        (TreeR.mul_pos (TreeR.mul_pos hg (TreeR.mul_pos ha ha)) (TreeR.mul_pos hg (TreeR.mul_pos hu hu)))

theorem opposite_sign (t d : F) (n m : TreeN) :
    let a := axis p t n false
    let b := axis p t m true
    let l := axis p (-t) n false
    let r := axis p (-t) m true
    B l (c111Contrast p d l r) = -(B a (c111Contrast p d a b)) := by
    dsimp only
    rw [(observed_turn p (-t) d n m).2.1,(observed_turn p t d n m).2.1,
        (outputs p (-t) n).1,(outputs p (-t) m).2,(outputs p t n).1,(outputs p t m).2,
        neg_neg,mul_neg,quadruple,quadruple,← neg_add,← neg_add,mul_neg,neg_mul,
        mul_comm (G*((𝟙 + -t)*(𝟙 + -t))) (G*((𝟙+t)*(𝟙+t)))]

theorem same_energy (t : F) :
    omegaHaarCompletion_energy p (joined p t) = omegaHaarCompletion_energy p (joined p (-t)) := by
    rw [joined_source,joined_source,neg_neg,
        ff_drp_calibrated_source_energy p apparatus rfl u (TreeN.zero_le u),
        ff_drp_calibrated_source_energy p apparatus rfl u (TreeN.zero_le u),add_comm]

end CNNA.GeometricFeed
