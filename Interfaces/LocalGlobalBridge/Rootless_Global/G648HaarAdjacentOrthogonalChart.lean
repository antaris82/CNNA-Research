import Rootless_Global.G647HaarQuaternionLieBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r175UnitResidual (p : OmegaNode TreeN.zero) (C A : R174Vector p) (r k : R175Scalar) :=
  omegaHaarCompletion_scale p k (r168Residual p C A r)

theorem r175UnitResidual_pair (p : OmegaNode TreeN.zero) (C A V : R174Vector p) (r k : R175Scalar) :
    omegaHaarCompletion_pair p (r175UnitResidual p C A r k) V =
      k*(omegaHaarCompletion_pair p C V + -(r*omegaHaarCompletion_pair p A V)) := by
  unfold r175UnitResidual
  rw [omegaHaarCompletion_pair_scale_left,r168Residual_pair]

theorem r175UnitResidual_norm (p : OmegaNode TreeN.zero) (C A : R174Vector p) (r k : R175Scalar)
    (hC : omegaHaarCompletion_pair p C C=𝟙) (hA : omegaHaarCompletion_pair p A A=𝟙)
    (hCA : omegaHaarCompletion_pair p C A=r) (hk : (k*k)*(𝟙 + -(r*r))=𝟙) :
    omegaHaarCompletion_pair p (r175UnitResidual p C A r k) (r175UnitResidual p C A r k)=𝟙 := by
  have h : omegaHaarCompletion_pair p (r168Residual p C A r) (r168Residual p C A r) = 𝟙 + -(r*r) := by
    rw [r168Residual_pair,r168Residual_right_pair,r168Residual_right_pair,hC,hCA,
      omegaHaarCompletion_pair_comm p A C,hCA,hA,mul_one,add_neg_cancel,mul_zero,neg_zero,add_zero]
  unfold r175UnitResidual
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h,← mul_assoc,hk]

theorem r175UnitResidual_recover (p : OmegaNode TreeN.zero) (C A : R174Vector p) (r k s : R175Scalar)
    (hs : s*k=𝟙) : r169Frame p A (r175UnitResidual p C A r k) r s=C := by
  unfold r169Frame r175UnitResidual
  rw [omegaHaarCompletion_scale_mul,hs,omegaHaarCompletion_scale_one]
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,r168Residual_right_pair]
  rw [add_comm (r*omegaHaarCompletion_pair p V A),add_assoc,neg_add_cancel,add_zero]

theorem r175ZeroFrame (p : OmegaNode TreeN.zero) (A B : R174Vector p) :
    r169Frame p A B 𝟘 𝟘=omegaHaarCompletion_zero p := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem r175Frame_coordinates_first (p : OmegaNode TreeN.zero) (F : R175Frame p) :
    r175Embed p F ⟨𝟙,𝟘,𝟘,𝟘⟩=F.a := by
  unfold r175Embed
  rw [r169Frame_first,r175ZeroFrame,omegaHaarCompletion_add_zero]

theorem r175Frame_coordinates_second (p : OmegaNode TreeN.zero) (F : R175Frame p) :
    r175Embed p F ⟨𝟘,𝟙,𝟘,𝟘⟩=F.b := by
  unfold r175Embed
  rw [r169Frame_second,r175ZeroFrame,omegaHaarCompletion_add_zero]

theorem r175OrthoFrame_from_cross (p : OmegaNode TreeN.zero) (A B C D : R174Vector p)
    (r t k l : R175Scalar) (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p C D)
    (hr : omegaHaarCompletion_pair p A C=r) (ht : omegaHaarCompletion_pair p B D=t)
    (hAD : omegaHaarCompletion_pair p A D=𝟘) (hBC : omegaHaarCompletion_pair p B C=𝟘)
    (hk : (k*k)*(𝟙 + -(r*r))=𝟙) (hl : (l*l)*(𝟙 + -(t*t))=𝟙) :
    ∃ F : R175Frame p, F.a=A ∧ F.b=B ∧
      let s := k*(𝟙 + -(r*r))
      let w := l*(𝟙 + -(t*t))
      C=r175Embed p F ⟨r,𝟘,s,𝟘⟩ ∧ D=r175Embed p F ⟨𝟘,t,𝟘,w⟩ := by
  let E := r175UnitResidual p C A r k
  let G := r175UnitResidual p D B t l
  have hCA := (omegaHaarCompletion_pair_comm p C A).trans hr
  have hDB := (omegaHaarCompletion_pair_comm p D B).trans ht
  have hCB := (omegaHaarCompletion_pair_comm p C B).trans hBC
  have hDA := (omegaHaarCompletion_pair_comm p D A).trans hAD
  have hAB := (omegaHaarCompletion_pair_comm p A B).trans hE.2.2
  have hEA : omegaHaarCompletion_pair p E A=𝟘 := by
    unfold E
    rw [r175UnitResidual_pair,hCA,hE.1,mul_one,add_neg_cancel,mul_zero]
  have hEB : omegaHaarCompletion_pair p E B=𝟘 := by
    unfold E
    rw [r175UnitResidual_pair,hCB,hAB,mul_zero,neg_zero,add_zero,mul_zero]
  have hGA : omegaHaarCompletion_pair p G A=𝟘 := by
    unfold G
    rw [r175UnitResidual_pair,hDA,hE.2.2,mul_zero,neg_zero,add_zero,mul_zero]
  have hGB : omegaHaarCompletion_pair p G B=𝟘 := by
    unfold G
    rw [r175UnitResidual_pair,hDB,hE.2.1,mul_one,add_neg_cancel,mul_zero]
  have hGE : omegaHaarCompletion_pair p G E=𝟘 := by
    have hED : omegaHaarCompletion_pair p E D=𝟘 := by
      unfold E
      rw [r175UnitResidual_pair,(omegaHaarCompletion_pair_comm p C D).trans hF.2.2,hAD,
        mul_zero,neg_zero,add_zero,mul_zero]
    unfold G
    rw [r175UnitResidual_pair,(omegaHaarCompletion_pair_comm p D E).trans hED,
      (omegaHaarCompletion_pair_comm p B E).trans hEB,mul_zero,neg_zero,add_zero,mul_zero]
  have hEE := r175UnitResidual_norm p C A r k hF.1 hE.1 hCA hk
  have hGG := r175UnitResidual_norm p D B t l hF.2.1 hE.2.1 hDB hl
  let F : R175Frame p := ⟨A,B,E,G,hE,⟨hEE,hGG,hGE⟩,
    (omegaHaarCompletion_pair_comm p A E).trans hEA,(omegaHaarCompletion_pair_comm p A G).trans hGA,
    (omegaHaarCompletion_pair_comm p B E).trans hEB,(omegaHaarCompletion_pair_comm p B G).trans hGB⟩
  let s := k*(𝟙 + -(r*r))
  let w := l*(𝟙 + -(t*t))
  have hs : s*k=𝟙 := by
    unfold s
    rw [mul_right_comm k (𝟙 + -(r*r)) k,hk]
  have hw : w*l=𝟙 := by
    unfold w
    rw [mul_right_comm l (𝟙 + -(t*t)) l,hl]
  refine ⟨F,rfl,rfl,?_,?_⟩
  · change C=omegaHaarCompletion_add p (r169Frame p A B r 𝟘) (r169Frame p E G s 𝟘)
    unfold r169Frame
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    exact (r175UnitResidual_recover p C A r k s hs).symm
  · change D=omegaHaarCompletion_add p (r169Frame p A B 𝟘 t) (r169Frame p E G 𝟘 w)
    unfold r169Frame
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    exact (r175UnitResidual_recover p D B t l w hw).symm

theorem r175SecondWedge_cert : Cliff.checkB
    (r175Wedge ⟨vv i0,PE.zero,vv i2,PE.zero⟩ ⟨PE.zero,vv i1,PE.zero,vv i3⟩)
    ⟨vv i0*vv i1,PE.zero,-(vv i2*vv i1),vv i0*vv i3,PE.zero,vv i2*vv i3⟩=true := by decide +kernel

theorem r175SecondWedge (r t s w : R175Scalar) :
    r175Wedge ⟨r,𝟘,s,𝟘⟩ ⟨𝟘,t,𝟘,w⟩=r175Second (r*t) (r*w) (-(s*t)) (s*w) :=
  Cliff.eqB_of_check (lookup [r,t,s,w]) r175SecondWedge_cert

theorem r175FirstWedge_cert : Cliff.checkB
    (r175Wedge ⟨PE.one,PE.zero,PE.zero,PE.zero⟩ ⟨PE.zero,PE.one,PE.zero,PE.zero⟩)
    ⟨PE.one,PE.zero,PE.zero,PE.zero,PE.zero,PE.zero⟩=true := by decide +kernel

theorem r175FirstWedge : r175Wedge (⟨𝟙,𝟘,𝟘,𝟘⟩ : R175Coordinates) ⟨𝟘,𝟙,𝟘,𝟘⟩=r175E12 :=
  Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r175FirstWedge_cert

theorem r175Adjacent_frame_actions (p : OmegaNode TreeN.zero) (A B C D : R174Vector p)
    (r t k l : R175Scalar) (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p C D)
    (hr : omegaHaarCompletion_pair p A C=r) (ht : omegaHaarCompletion_pair p B D=t)
    (hAD : omegaHaarCompletion_pair p A D=𝟘) (hBC : omegaHaarCompletion_pair p B C=𝟘)
    (hk : (k*k)*(𝟙 + -(r*r))=𝟙) (hl : (l*l)*(𝟙 + -(t*t))=𝟙) :
    ∃ F : R175Frame p, let s := k*(𝟙 + -(r*r)); let w := l*(𝟙 + -(t*t))
      (∀ U, r175SimpleAction p A B U=r175BivAction p F r175E12 U) ∧
      (∀ U, r175SimpleAction p C D U=r175BivAction p F (r175Second (r*t) (r*w) (-(s*t)) (s*w)) U) := by
  obtain ⟨F,ha,hb,hc,hd⟩ := r175OrthoFrame_from_cross p A B C D r t k l hE hF hr ht hAD hBC hk hl
  refine ⟨F,?_,?_⟩
  · intro U
    rw [← r175FirstWedge,r175SimpleAction_bridge,r175Frame_coordinates_first,r175Frame_coordinates_second,ha,hb]
  · intro U
    rw [← r175SecondWedge,r175SimpleAction_bridge,← hc,← hd]

end Rootless
end LocalStar
