import Rootless_Global.G661HaarLorentzLieGeneration
import Rootless_Global.G662HaarSplitLieGeneration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r177Reflection_image (p : OmegaNode TreeN.zero) (P : R165Endo p) (U : R174Vector p)
    (h : P U=U) : r165ProjectorReflection p P U=U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  exact r176Reflection_pair_image p P V U h

theorem r177Reflection_kernel (p : OmegaNode TreeN.zero) (P : R165Endo p) (U : R174Vector p)
    (h : P U=omegaHaarCompletion_zero p) : r165ProjectorReflection p P U=omegaHaarCompletion_neg p U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_neg_right]
  exact r176Reflection_pair_kernel p P V U h

theorem r177Frame_diagonal (p : OmegaNode TreeN.zero) (F : R175Frame p) (S : R165Endo p)
    (hS : R165SelfAdjoint p S) (g : R175Coordinates)
    (ha : S F.a=omegaHaarCompletion_scale p g.y1 F.a)
    (hb : S F.b=omegaHaarCompletion_scale p g.y2 F.b)
    (hc : S F.c=omegaHaarCompletion_scale p g.y3 F.c)
    (hd : S F.d=omegaHaarCompletion_scale p g.y4 F.d) (x : R175Coordinates) :
    S (r175Embed p F x)=r175Embed p F (r177SignVector g x) := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [← hS V (r175Embed p F x),omegaHaarCompletion_pair_comm p (S V) (r175Embed p F x),
    r175Embed_pair_left,← hS F.a V,← hS F.b V,← hS F.c V,← hS F.d V,ha,hb,hc,hd]
  simp only [omegaHaarCompletion_pair_scale_left]
  rw [omegaHaarCompletion_pair_comm p V (r175Embed p F (r177SignVector g x)),r175Embed_pair_left]
  change (x.y1*(g.y1*omegaHaarCompletion_pair p F.a V)+x.y2*(g.y2*omegaHaarCompletion_pair p F.b V))+
    (x.y3*(g.y3*omegaHaarCompletion_pair p F.c V)+x.y4*(g.y4*omegaHaarCompletion_pair p F.d V)) = _
  have h (s t z : R175Scalar) : s*(t*z)=(t*s)*z := by rw [← mul_assoc,mul_comm s t]
  rw [h x.y1 g.y1 _,h x.y2 g.y2 _,h x.y3 g.y3 _,h x.y4 g.y4 _] <;> rfl

theorem r177Scale_negOne (p : OmegaNode TreeN.zero) (U : R174Vector p) :
    omegaHaarCompletion_scale p (-𝟙) U=omegaHaarCompletion_neg p U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]

theorem r177Lorentz_frame_diagonal (p : OmegaNode TreeN.zero) (F : R175Frame p) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (ha : P F.a=F.a)
    (hb : P F.b=omegaHaarCompletion_zero p) (hc : P F.c=omegaHaarCompletion_zero p)
    (hd : P F.d=omegaHaarCompletion_zero p) (x : R175Coordinates) :
    r165ProjectorReflection p P (r175Embed p F x)=r175Embed p F (r177SignVector r177LorentzSigns x) := by
  apply r177Frame_diagonal p F _ (r177Reflection_selfAdjoint p P hP)
  · rw [r177Reflection_image p P F.a ha]
    exact (omegaHaarCompletion_scale_one p F.a).symm
  · rw [r177Reflection_kernel p P F.b hb]
    exact (r177Scale_negOne p F.b).symm
  · rw [r177Reflection_kernel p P F.c hc]
    exact (r177Scale_negOne p F.c).symm
  · rw [r177Reflection_kernel p P F.d hd]
    exact (r177Scale_negOne p F.d).symm

theorem r177Split_frame_diagonal (p : OmegaNode TreeN.zero) (F : R175Frame p) (Q : R165Endo p)
    (hQ : R165SelfAdjoint p Q) (ha : Q F.a=F.a)
    (hb : Q F.b=omegaHaarCompletion_zero p) (hc : Q F.c=F.c)
    (hd : Q F.d=omegaHaarCompletion_zero p) (x : R175Coordinates) :
    r165ProjectorReflection p Q (r175Embed p F x)=r175Embed p F (r177SignVector r177SplitSigns x) := by
  apply r177Frame_diagonal p F _ (r177Reflection_selfAdjoint p Q hQ)
  · rw [r177Reflection_image p Q F.a ha]
    exact (omegaHaarCompletion_scale_one p F.a).symm
  · rw [r177Reflection_kernel p Q F.b hb]
    exact (r177Scale_negOne p F.b).symm
  · rw [r177Reflection_image p Q F.c hc]
    exact (omegaHaarCompletion_scale_one p F.c).symm
  · rw [r177Reflection_kernel p Q F.d hd]
    exact (r177Scale_negOne p F.d).symm

theorem r177Lorentz_action_eq (p : OmegaNode TreeN.zero) (F : R175Frame p) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (ha : P F.a=F.a)
    (hb : P F.b=omegaHaarCompletion_zero p) (hc : P F.c=omegaHaarCompletion_zero p)
    (hd : P F.d=omegaHaarCompletion_zero p) (B : r175Biv) (U : R174Vector p) :
    r177SignedAction p F r177LorentzSigns (r177SignBiv r177LorentzSigns B) U=
      r165ProjectorReflection p P (r175BivAction p F B U) := by
  apply r177SignedAction_twist p F r177LorentzSigns _ B U
  · exact one_mul _
  · change (-𝟙 : R175Scalar)*(-𝟙)=𝟙
    rw [neg_mul_neg,one_mul]
  · change (-𝟙 : R175Scalar)*(-𝟙)=𝟙
    rw [neg_mul_neg,one_mul]
  · change (-𝟙 : R175Scalar)*(-𝟙)=𝟙
    rw [neg_mul_neg,one_mul]
  · exact r177Lorentz_frame_diagonal p F P hP ha hb hc hd

theorem r177Split_action_eq (p : OmegaNode TreeN.zero) (F : R175Frame p) (Q : R165Endo p)
    (hQ : R165SelfAdjoint p Q) (ha : Q F.a=F.a)
    (hb : Q F.b=omegaHaarCompletion_zero p) (hc : Q F.c=F.c)
    (hd : Q F.d=omegaHaarCompletion_zero p) (B : r175Biv) (U : R174Vector p) :
    r177SignedAction p F r177SplitSigns (r177SignBiv r177SplitSigns B) U=
      r165ProjectorReflection p Q (r175BivAction p F B U) := by
  apply r177SignedAction_twist p F r177SplitSigns _ B U
  · exact one_mul _
  · change (-𝟙 : R175Scalar)*(-𝟙)=𝟙
    rw [neg_mul_neg,one_mul]
  · exact one_mul _
  · change (-𝟙 : R175Scalar)*(-𝟙)=𝟙
    rw [neg_mul_neg,one_mul]
  · exact r177Split_frame_diagonal p F Q hQ ha hb hc hd

theorem r177Embed_13 (p : OmegaNode TreeN.zero) (F : R175Frame p) (x z : R175Scalar) :
    r175Embed p F ⟨x,𝟘,z,𝟘⟩=r169Frame p F.a F.c x z := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_comm p V (r175Embed p F _),r175Embed_pair_left,
    omegaHaarCompletion_pair_comm p V (r169Frame p F.a F.c x z),r169Frame_pair_left]
  simp only [zero_mul,add_zero]

theorem r177Embed_24 (p : OmegaNode TreeN.zero) (F : R175Frame p) (y w : R175Scalar) :
    r175Embed p F ⟨𝟘,y,𝟘,w⟩=r169Frame p F.b F.d y w := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_comm p V (r175Embed p F _),r175Embed_pair_left,
    omegaHaarCompletion_pair_comm p V (r169Frame p F.b F.d y w),r169Frame_pair_left]
  simp only [zero_mul,zero_add]

theorem r177Fixed_tail (p : OmegaNode TreeN.zero) (Q : R165Endo p) (hQ : R165SelfAdjoint p Q)
    (A C : R174Vector p) (r s : R175Scalar) (hs : s≠𝟘)
    (ha : Q A=A) (h : Q (r169Frame p A C r s)=r169Frame p A C r s) : Q C=C := by
  rw [r176SelfAdjoint_frame p Q hQ,ha] at h
  apply omegaHaarCompletion_pair_ext p
  intro V
  have hh := congrArg (omegaHaarCompletion_pair p V) h
  rw [r169Frame_pair_right,r169Frame_pair_right] at hh
  exact TreeR.mul_left_cancel_of_ne hs (CRing.add_left_cancel hh)

theorem r177Kernel_tail (p : OmegaNode TreeN.zero) (Q : R165Endo p) (hQ : R165SelfAdjoint p Q)
    (A C : R174Vector p) (r s : R175Scalar) (hs : s≠𝟘)
    (ha : Q A=omegaHaarCompletion_zero p)
    (h : Q (r169Frame p A C r s)=omegaHaarCompletion_zero p) : Q C=omegaHaarCompletion_zero p := by
  rw [r176SelfAdjoint_frame p Q hQ,ha] at h
  apply omegaHaarCompletion_pair_ext p
  intro V
  have hh := congrArg (omegaHaarCompletion_pair p V) h
  rw [r169Frame_pair_right,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add] at hh
  apply TreeR.mul_left_cancel_of_ne hs
  rw [omegaHaarCompletion_pair_zero_right,mul_zero]
  exact hh

end Rootless
end LocalStar
