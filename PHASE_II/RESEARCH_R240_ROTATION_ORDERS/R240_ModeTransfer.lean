import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r240_cert_mode_step_u : polyCheck ((((PE.one+PE.one)*(PE.one+PE.one))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+((-((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero))))+((-((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(PE.var (TreeN.succ TreeN.zero))))) (((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.one+PE.one)*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r240_alg_mode_step_u (l u v : TreeR QStar) : ((((𝟙+𝟙)*(𝟙+𝟙))*(l*u))+((-((𝟙+𝟙)*u))+((-((𝟙+𝟙)*v))+u))) = (((((𝟙+𝟙)*l)+(-𝟙))*u)+(-((𝟙+𝟙)*(v+(-(l*u)))))) :=
  polyCheck_sound (ρ := lookup [l,u,v]) r240_cert_mode_step_u

private theorem r240_cert_mode_step_z : polyCheck ((((PE.one+PE.one)*(PE.one+PE.one))*((PE.one+(-(PE.var TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))+((-((PE.one+PE.one)*PE.zero))+((-((PE.one+PE.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))))) ((((PE.one+PE.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))+((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r240_alg_mode_step_z (l u v : TreeR QStar) : ((((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+(-l))*(l*u)))+((-((𝟙+𝟙)*𝟘))+((-((𝟙+𝟙)*((𝟙+(-l))*v)))+(v+(-(l*u)))))) = ((((𝟙+𝟙)*((𝟙+(-l))*l))*u)+((((𝟙+𝟙)*l)+(-𝟙))*(v+(-(l*u))))) :=
  polyCheck_sound (ρ := lookup [l,u,v]) r240_cert_mode_step_z

private theorem r240_cert_mode_plane : polyCheck (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(-((PE.var (TreeN.succ TreeN.zero))*((((PE.one+PE.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) ((((((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.one+PE.one)*((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((((PE.one+PE.one)*((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+((((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
private theorem r240_alg_mode_plane (l r x y u z : TreeR QStar) : ((x*(((((𝟙+𝟙)*l)+(-𝟙))*u)+(-((𝟙+𝟙)*z))))+(y*(-(r*((((𝟙+𝟙)*((𝟙+(-l))*l))*u)+((((𝟙+𝟙)*l)+(-𝟙))*z)))))) = ((((((((𝟙+𝟙)*l)+(-𝟙))*x)+(-(((𝟙+𝟙)*(r*((𝟙+(-l))*l)))*y)))*u)+(((((𝟙+𝟙)*(r*((𝟙+(-l))*l)))*x)+((((𝟙+𝟙)*l)+(-𝟙))*y))*(-(r*z))))+((((𝟙+𝟙)*x)*z)*(((r*r)*((𝟙+(-l))*l))+(-𝟙)))) :=
  polyCheck_sound (ρ := lookup [l,r,x,y,u,z]) r240_cert_mode_plane

private theorem r240_cert_mode_norm : polyCheck (((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one)))+(((PE.one+PE.one)*((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero))))*((PE.one+PE.one)*((PE.var (TreeN.succ TreeN.zero))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))))) (PE.one+((((PE.one+PE.one)*(PE.one+PE.one))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))*((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
private theorem r240_alg_mode_norm (l r : TreeR QStar) : (((((𝟙+𝟙)*l)+(-𝟙))*(((𝟙+𝟙)*l)+(-𝟙)))+(((𝟙+𝟙)*(r*((𝟙+(-l))*l)))*((𝟙+𝟙)*(r*((𝟙+(-l))*l))))) = (𝟙+((((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+(-l))*l))*(((r*r)*((𝟙+(-l))*l))+(-𝟙)))) :=
  polyCheck_sound (ρ := lookup [l,r]) r240_cert_mode_norm

def r240ModeCoord (l r : TreeR QStar) : r173RotationCoord :=
  (omegaRealTwo*l + -𝟙, omegaRealTwo*(r*((𝟙 + -l)*l)))

theorem r240_mode_coord_unit (l r : TreeR QStar) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) :
    r173RotationUnit (r240ModeCoord l r) := by
  change (omegaRealTwo*l + -𝟙)*(omegaRealTwo*l + -𝟙) +
    (omegaRealTwo*(r*((𝟙 + -l)*l)))*(omegaRealTwo*(r*((𝟙 + -l)*l))) = 𝟙
  refine (r240_alg_mode_norm l r).trans ?_
  rw [hr,add_neg_cancel,mul_zero,add_zero]

theorem r240_mode_step_U_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U C : R174Vector p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d U) =
      (omegaRealTwo*l + -𝟙)*omegaHaarCompletion_pair p C U +
        -(omegaRealTwo*omegaHaarCompletion_pair p C (omegaHaarAngleTransverse p d l U)) := by
  rw [omegaHaarCompletion_responseStep_pair_expand,omegaHaarAngleMode_product p a d l U h,h.1,
    omegaHaarCompletion_pair_scale_right]
  unfold omegaHaarAngleTransverse
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  exact r240_alg_mode_step_u l _ _

theorem r240_mode_step_Z_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U C : R174Vector p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d (omegaHaarAngleTransverse p d l U)) =
      (omegaRealTwo*((𝟙 + -l)*l))*omegaHaarCompletion_pair p C U +
      (omegaRealTwo*l + -𝟙)*omegaHaarCompletion_pair p C (omegaHaarAngleTransverse p d l U) := by
  rw [omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarAngleTransverse_projector p d l U,
    omegaHaarCompletion_reminimize_scale,omegaHaarAngleMode_product p a d l U h,
    omegaHaarAngleTransverse_projector_zero p a d l U h,omegaHaarCompletion_pair_zero_right]
  simp only [omegaHaarCompletion_pair_scale_right]
  unfold omegaHaarAngleTransverse
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  exact r240_alg_mode_step_z l _ _

theorem r240_mode_V_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U C : R174Vector p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p C (omegaHaarSpectralComplex p a d r U) =
      -(r*omegaHaarCompletion_pair p C (omegaHaarAngleTransverse p d l U)) := by
  unfold omegaHaarSpectralComplex
  rw [omegaHaarAngleMode_commutator p a d l U h,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,mul_neg]

theorem r240_mode_step_V_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U C : R174Vector p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d (omegaHaarSpectralComplex p a d r U)) =
      -(r*omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d (omegaHaarAngleTransverse p d l U))) := by
  refine (omegaHaarCompletion_responseStep_reverseAdjoint p d a C _).symm.trans ?_
  refine (r240_mode_V_pair p a d l r U (omegaHaarCompletion_responseStep p d a C) h).trans ?_
  exact congrArg (fun x : TreeR QStar => -(r*x)) (omegaHaarCompletion_responseStep_reverseAdjoint p d a C _)

theorem r240_mode_plane_step (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U : R174Vector p) (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarCompletion_responseStep p a d (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U (r173RotationMul (r240ModeCoord l r) (x,y)).1
        (r173RotationMul (r240ModeCoord l r) (x,y)).2 := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a C (omegaHaarSpectralPlane p a d r U x y)]
  unfold omegaHaarSpectralPlane
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  rw [omegaHaarCompletion_responseStep_reverseAdjoint p d a C U,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a C (omegaHaarSpectralComplex p a d r U),
    r240_mode_step_U_pair p a d l U C h,r240_mode_step_V_pair p a d l r U C h,
    r240_mode_step_Z_pair p a d l U C h,r240_mode_V_pair p a d l r U C h]
  refine (r240_alg_mode_plane l r x y (omegaHaarCompletion_pair p C U)
    (omegaHaarCompletion_pair p C (omegaHaarAngleTransverse p d l U))).trans ?_
  rw [hr,add_neg_cancel,mul_zero,add_zero]
  rfl

theorem r240_mode_iterate (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U : R174Vector p) (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (n : TreeN) (z : r173RotationCoord) :
    omegaHaarCompletion_responseIterate p a d n (omegaHaarSpectralPlane p a d r U z.1 z.2) =
      omegaHaarSpectralPlane p a d r U (r173RotationMul (r240Powers (r240ModeCoord l r) n) z).1
        (r173RotationMul (r240Powers (r240ModeCoord l r) n) z).2 := by
  induction n with
  | nil =>
    change omegaHaarSpectralPlane p a d r U z.1 z.2 =
      omegaHaarSpectralPlane p a d r U (r173RotationMul r173RotationOne z).1 (r173RotationMul r173RotationOne z).2
    rw [r173Rotation_mul_comm r173RotationOne z,r173Rotation_mul_one]
  | cons k n ih =>
    cases k
    change omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n
      (omegaHaarSpectralPlane p a d r U z.1 z.2)) = _
    rw [ih,r240_mode_plane_step p a d l r U h hr]
    change omegaHaarSpectralPlane p a d r U
      (r173RotationMul (r240ModeCoord l r) (r173RotationMul (r240Powers (r240ModeCoord l r) n) z)).1
      (r173RotationMul (r240ModeCoord l r) (r173RotationMul (r240Powers (r240ModeCoord l r) n) z)).2 =
      omegaHaarSpectralPlane p a d r U
      (r173RotationMul (r173RotationMul (r240ModeCoord l r) (r240Powers (r240ModeCoord l r) n)) z).1
      (r173RotationMul (r173RotationMul (r240ModeCoord l r) (r240Powers (r240ModeCoord l r) n)) z).2
    rw [r173Rotation_mul_assoc]

theorem r240_mode_return_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U : R174Vector p) (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (hne : U ≠ omegaHaarCompletion_zero p) (n : TreeN) :
    (∀ x y : TreeR QStar, omegaHaarCompletion_responseIterate p a d n (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U x y) ↔ r240Powers (r240ModeCoord l r) n = r173RotationOne := by
  constructor
  · intro he
    have hh := r240_mode_iterate p a d l r U h hr n r173RotationOne
    rw [r173Rotation_mul_one] at hh
    have he' := hh.symm.trans (he 𝟙 𝟘)
    exact Prod.ext (omegaHaarSpectralPlane_coordinates_injective p a d r l U h hr hne _ _ _ _ he').1
      (omegaHaarSpectralPlane_coordinates_injective p a d r l U h hr hne _ _ _ _ he').2
  · intro he x y
    have hh := r240_mode_iterate p a d l r U h hr n (x,y)
    rw [he,r173Rotation_mul_comm r173RotationOne (x,y),r173Rotation_mul_one] at hh
    exact hh

theorem r240_mode_no_positive_period (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U : R174Vector p) (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (hne : U ≠ omegaHaarCompletion_zero p)
    (num : TreeZ) (den : TreeN)
    (ht : r235Embed (TreeZ.ofN (TreeN.succ (TreeN.succ den)))*((r240ModeCoord l r).1+(r240ModeCoord l r).1) = r235Embed num)
    (hc : ∃ u v : TreeZ, num*u+TreeZ.ofN (TreeN.succ (TreeN.succ den))*v = 𝟙) (n : TreeN) :
    ¬ (∀ X : R174Vector p, omegaHaarCompletion_responseIterate p a d (TreeN.succ n) X = X) := by
  intro he
  have hp := (r240_mode_return_iff p a d l r U h hr hne (TreeN.succ n)).mp
    (fun x y => he (omegaHaarSpectralPlane p a d r U x y))
  exact r240_positive_power_no_return_coprime (r240ModeCoord l r) (r240_mode_coord_unit l r hr) num den ht hc n
    (congrArg Prod.fst hp)

theorem r240_mode_three_steps (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l r : TreeR QStar) (U : R174Vector p) (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (hne : U ≠ omegaHaarCompletion_zero p)
    (ht : (r240ModeCoord l r).1+(r240ModeCoord l r).1 = -𝟙) :
    ∀ x y : TreeR QStar, omegaHaarCompletion_responseIterate p a d (TreeN.succ (TreeN.succ TreeN.one))
      (omegaHaarSpectralPlane p a d r U x y) = omegaHaarSpectralPlane p a d r U x y := by
  apply (r240_mode_return_iff p a d l r U h hr hne _).mpr
  change r173RotationMul (r240ModeCoord l r) (r173RotationMul (r240ModeCoord l r)
    (r173RotationMul (r240ModeCoord l r) r173RotationOne)) = r173RotationOne
  rw [r173Rotation_mul_one]
  exact r240_order_three_cube (r240ModeCoord l r) (r240_mode_coord_unit l r hr) ht

end LocalStar.Rootless
