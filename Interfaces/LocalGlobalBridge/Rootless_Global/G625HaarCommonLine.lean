import Rootless_Global.G624HaarMarkedPolarCertificate

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r171FrameMember (p : OmegaNode TreeN.zero) (B X U : OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∃ x y : TreeR QStar, U = r169Frame p B X x y

theorem r171Frame_common_coordinates (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v h : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘)
    (hB : omegaHaarCompletion_pair p B B = m)
    (hX : omegaHaarCompletion_pair p X X = u)
    (hY : omegaHaarCompletion_pair p Y Y = v)
    (hx : omegaHaarCompletion_pair p X B = 𝟘)
    (hy : omegaHaarCompletion_pair p Y B = 𝟘)
    (hc : omegaHaarCompletion_pair p X Y = h)
    (hd : u*v ≠ h*h) (x y s t : TreeR QStar) :
    r169Frame p B X x y = r169Frame p B Y s t ↔ x=s ∧ y=𝟘 ∧ t=𝟘 := by
  constructor
  · intro he
    have hb := congrArg (fun Z => omegaHaarCompletion_pair p Z B) he
    simp only [r169Frame_pair_left,hB,hx,hy,mul_zero,add_zero] at hb
    rw [mul_comm x m,mul_comm s m] at hb
    have hbx := (omegaHaarCompletion_pair_comm p B X).trans hx
    have hby := (omegaHaarCompletion_pair_comm p B Y).trans hy
    have hyx := (omegaHaarCompletion_pair_comm p Y X).trans hc
    have h1 := congrArg (fun Z => omegaHaarCompletion_pair p Z X) he
    simp only [r169Frame_pair_left,hbx,hX,hyx,mul_zero,zero_add] at h1
    have h2 := congrArg (fun Z => omegaHaarCompletion_pair p Z Y) he
    simp only [r169Frame_pair_left,hby,hc,hY,mul_zero,zero_add] at h2
    have h3 : (u*v)*y = (h*h)*y := calc
      _ = v*(y*u) := by simp only [mul_comm,mul_left_comm]
      _ = v*(t*h) := congrArg (fun w => v*w) h1
      _ = h*(t*v) := by simp only [mul_comm,mul_left_comm]
      _ = h*(y*h) := congrArg (fun w => h*w) h2.symm
      _ = _ := by simp only [mul_comm,mul_left_comm]
    have hn : u*v + -(h*h) ≠ 𝟘 := fun h0 => hd (CRing.eq_of_add_neg_eq_zero h0)
    have hz : (u*v + -(h*h))*y = 𝟘 := by
      rw [right_distrib,neg_mul,h3,add_neg_cancel]
    have hy0 := TreeR.eq_zero_of_mul_eq_zero_of_ne hn hz
    rw [hy0,zero_mul,mul_comm t v] at h2
    exact ⟨TreeR.mul_left_cancel_of_ne hm hb,hy0,TreeR.eq_zero_of_mul_eq_zero_of_ne hv h2.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    unfold r169Frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]

theorem r171Frame_intersection (p : OmegaNode TreeN.zero) (B X Y U : OmegaHaarNamedEnergyCompletion p)
    (m u v h : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘)
    (hB : omegaHaarCompletion_pair p B B = m)
    (hX : omegaHaarCompletion_pair p X X = u)
    (hY : omegaHaarCompletion_pair p Y Y = v)
    (hx : omegaHaarCompletion_pair p X B = 𝟘)
    (hy : omegaHaarCompletion_pair p Y B = 𝟘)
    (hc : omegaHaarCompletion_pair p X Y = h) (hd : u*v ≠ h*h) :
    r171FrameMember p B X U ∧ r171FrameMember p B Y U ↔
      ∃ x : TreeR QStar, U = omegaHaarCompletion_scale p x B := by
  constructor
  · rintro ⟨⟨x,y,h1⟩,⟨s,t,h2⟩⟩
    obtain ⟨_,hy0,_⟩ := (r171Frame_common_coordinates p B X Y m u v h hm hv hB hX hY hx hy hc hd x y s t).mp (h1.symm.trans h2)
    refine ⟨x,?_⟩
    rw [h1,hy0]
    unfold r169Frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  · rintro ⟨x,h1⟩
    constructor
    · refine ⟨x,𝟘,?_⟩
      rw [h1]
      unfold r169Frame
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    · refine ⟨x,𝟘,?_⟩
      rw [h1]
      unfold r169Frame
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem r171NestedResidual_nondegenerate (a z m : TreeR QStar)
    (ha : a ≠ 𝟘) (haz : a ≠ z) (hc : (𝟙 + -(z*m)) ≠ 𝟘) :
    (a*(𝟙 + -(a*m)))*(z*(𝟙 + -(z*m))) ≠ (a + -(a*(z*m)))*(a + -(a*(z*m))) := by
  intro he
  have hA : a + -(a*(z*m)) = a*(𝟙 + -(z*m)) := by
    rw [left_distrib,mul_one,mul_neg]
  rw [hA] at he
  have hL : (a*(𝟙 + -(a*m)))*(z*(𝟙 + -(z*m))) =
      (a*(𝟙 + -(z*m)))*(z*(𝟙 + -(a*m))) := by simp only [mul_comm,mul_left_comm,mul_assoc]
  rw [hL] at he
  have hf := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' ha hc) he
  rw [left_distrib,mul_one,mul_neg,left_distrib,mul_one,mul_neg] at hf
  have hz : z*(a*m) = a*(z*m) := by simp only [mul_left_comm]
  rw [hz] at hf
  exact haz (CRing.add_right_cancel hf).symm

theorem r171WeightQ_injective (n k : TreeN) (h : r168WeightQ n = r168WeightQ k) : n=k := by
  unfold r168WeightQ at h
  have hn := CRing.add_left_cancel h
  have hi := congrArg (fun x : QStar => -x) hn
  rw [neg_neg,neg_neg] at hi
  have hj := congrArg (fun x : QStar => inv x) hi
  rw [inv_inv' (natCast_succ_ne_zero n),inv_inv' (natCast_succ_ne_zero k)] at hj
  exact TreeN.succ_injective (natCast_injective hj)

theorem r171MarkedWeight_ne (cs es : List TreeN) (h : countL cs ≠ countL es) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs ≠ 𝟙 + -r164MarkedShellReciprocal es := by
  rw [r168MarkedWeight_real,r168MarkedWeight_real]
  exact fun he => h (r171WeightQ_injective _ _ (TreeR.ofQ_injective he))

theorem r171MarkedWeight_ne_zero (cs : List TreeN) (h : TreeN.PathLT TreeN.zero (countL cs)) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs ≠ 𝟘 := by
  rw [r168MarkedWeight_real]
  exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ h))

theorem r171MarkedResidual_ne_zero (ds es : List TreeN) (h : TreeN.PathLT TreeN.zero (countL es)) :
    ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal ds))) ≠ 𝟘 := by
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal ds),r168MarkedResidual_real]
  exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ h))

theorem r171MarkedLeft_intersection (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ i, InL i cs → InL i es) (hne : countL cs ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hz : TreeN.PathLT TreeN.zero (countL es)) (U : OmegaHaarNamedEnergyCompletion p) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
    r171FrameMember p B X U ∧ r171FrameMember p B Y U ↔ ∃ x : TreeR QStar, U = omegaHaarCompletion_scale p x B := by
  dsimp only
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd (hsub c hv)
  have hcross := r169MarkedLeftChange_cross p v c cs ds es hc hd he hv hsub
  have hn := r171MarkedResidual_ne_zero ds es hz
  have hc0 : (𝟙 : TreeR QStar) + -((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal ds)) ≠ 𝟘 := by
    intro eq
    exact hn (by rw [eq,mul_zero])
  exact r171Frame_intersection p _ _ _ U _ _ _ _ (r171MarkedWeight_ne_zero ds hm) hn hB hu hw hX hY hcross
    (r171NestedResidual_nondegenerate _ _ _ (r171MarkedWeight_ne_zero cs ha) (r171MarkedWeight_ne cs es hne) hc0)

theorem r171MarkedRight_intersection (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ i, InL i ds → InL i es) (hne : countL ds ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hz : TreeN.PathLT TreeN.zero (countL es)) (U : OmegaHaarNamedEnergyCompletion p) :
    let A := r165ShellMode p v c cs
    let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
    r171FrameMember p A X U ∧ r171FrameMember p A Y U ↔ ∃ x : TreeR QStar, U = omegaHaarCompletion_scale p x A := by
  dsimp only
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal ds)] at hu
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal es)] at hw
  have hcross := r169MarkedRightChange_cross p v c cs ds es hc hd he hv hsub
  have hn := r171MarkedResidual_ne_zero cs es hz
  have hc0 : (𝟙 : TreeR QStar) + -((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal cs)) ≠ 𝟘 := by
    intro eq
    exact hn (by rw [eq,mul_zero])
  exact r171Frame_intersection p _ _ _ U _ _ _ _ (r171MarkedWeight_ne_zero cs ha) hn hA hu hw hX hY hcross
    (r171NestedResidual_nondegenerate _ _ _ (r171MarkedWeight_ne_zero ds hm) (r171MarkedWeight_ne ds es hne) hc0)

end Rootless
end LocalStar
