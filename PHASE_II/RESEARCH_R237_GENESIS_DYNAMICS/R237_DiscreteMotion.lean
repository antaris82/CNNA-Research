import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r237_cert_plane_add : polyCheck ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) ((((PE.var TreeN.zero)+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r237_alg_plane_add (x y a b u v : TreeR QStar) : (((x*u)+(y*v))+((a*u)+(b*v))) = (((x+a)*u)+((y+b)*v)) :=
  polyCheck_sound (ρ := lookup [x,y,a,b,u,v]) r237_cert_plane_add

private theorem r237_cert_plane_scale : polyCheck ((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r237_alg_plane_scale (c x y u v : TreeR QStar) : (c*((x*u)+(y*v))) = (((c*x)*u)+((c*y)*v)) :=
  polyCheck_sound (ρ := lookup [c,x,y,u,v]) r237_cert_plane_scale

private theorem r237_cert_plane_diff : polyCheck ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) ((((PE.var TreeN.zero)+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r237_alg_plane_diff (x y a b u v : TreeR QStar) : (((x*u)+(y*v))+(-((a*u)+(b*v)))) = (((x+(-a))*u)+((y+(-b))*v)) :=
  polyCheck_sound (ρ := lookup [x,y,a,b,u,v]) r237_cert_plane_diff

private theorem r237_cert_mid_x : polyCheck (((PE.one+(PE.var TreeN.zero))*((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ TreeN.zero))*(-((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r237_alg_mid_x (a b x y : TreeR QStar) : (((𝟙+a)*(((a*x)+(-(b*y)))+(-x)))+(-(b*(-(((b*x)+(a*y))+y))))) = ((((a*a)+(b*b))+(-𝟙))*x) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_mid_x

private theorem r237_cert_mid_y : polyCheck (((PE.one+(PE.var TreeN.zero))*((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-((PE.var (TreeN.succ TreeN.zero))*((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) (((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r237_alg_mid_y (a b x y : TreeR QStar) : (((𝟙+a)*(((b*x)+(a*y))+(-y)))+(-(b*(((a*x)+(-(b*y)))+x)))) = ((((a*a)+(b*b))+(-𝟙))*y) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_mid_y

private theorem r237_cert_osc : polyCheck (((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) (((PE.var TreeN.zero)+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r237_alg_osc (x y z : TreeR QStar) : ((x+(-y))+z) = ((x+z)+(-y)) :=
  polyCheck_sound (ρ := lookup [x,y,z]) r237_cert_osc

private theorem r237_cert_reverse_x : polyCheck (((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-((PE.var (TreeN.succ TreeN.zero))*(((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r237_alg_reverse_x (a b x y : TreeR QStar) : ((a*((a*x)+(b*y)))+(-(b*(((-b)*x)+(a*y))))) = (((a*a)+(b*b))*x) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_reverse_x

private theorem r237_cert_reverse_y : polyCheck (((PE.var (TreeN.succ TreeN.zero))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.var TreeN.zero)*(((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r237_alg_reverse_y (a b x y : TreeR QStar) : ((b*((a*x)+(b*y)))+(a*(((-b)*x)+(a*y)))) = (((a*a)+(b*b))*y) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_reverse_y

theorem r237_plane_add (o : OmegaNode TreeN.zero) (x y a b : TreeR QStar) :
    omegaHaarCompletion_add o (r230Plane o x y) (r230Plane o a b) = r230Plane o (x+a) (y+b) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r237_alg_plane_add _ _ _ _ _ _

theorem r237_plane_scale (o : OmegaNode TreeN.zero) (c x y : TreeR QStar) :
    omegaHaarCompletion_scale o c (r230Plane o x y) = r230Plane o (c*x) (c*y) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r237_alg_plane_scale _ _ _ _ _

theorem r237_plane_difference (o : OmegaNode TreeN.zero) (x y a b : TreeR QStar) :
    omegaHaarCompletion_difference o (r230Plane o x y) (r230Plane o a b) = r230Plane o (x + -a) (y + -b) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r237_alg_plane_diff _ _ _ _ _ _

theorem r237_centered_response (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_difference o (r235Iter o (TreeN.succ (TreeN.succ n)) X) (r235Iter o n X) =
      omegaHaarCompletion_scale o ((omegaRealTwo*omegaRealTwo)*r234D)
        (r230J o (r235Iter o (TreeN.succ n) X)) := by
  change omegaHaarCompletion_difference o (r234T o (r234T o (r235Iter o n X))) (r235Iter o n X) = _
  have h : r234Reverse o (r234T o (r235Iter o n X)) = r235Iter o n X :=
    omegaHaarCompletion_responseStep_inverse o _ _ _
  exact (congrArg (omegaHaarCompletion_difference o (r234T o (r234T o (r235Iter o n X)))) h.symm).trans
    (r234_response_antisym o (r234T o (r235Iter o n X)))

theorem r237_iter_plane_exists (o : OmegaNode TreeN.zero) (n : TreeN) (x y : TreeR QStar) :
    ∃ a b : TreeR QStar, r235Iter o n (r230Plane o x y) = r230Plane o a b := by
  induction n with
  | nil => exact ⟨x,y,rfl⟩
  | cons u n ih =>
    cases u
    obtain ⟨a,b,h⟩ := ih
    exact ⟨_,_,(congrArg (r234T o) h).trans (r234_T_plane o a b)⟩

theorem r237_oscillator_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    omegaHaarCompletion_add o (r234T o (r234T o (r230Plane o x y))) (r230Plane o x y) =
      omegaHaarCompletion_scale o (omegaRealTwo*r234Cos) (r234T o (r230Plane o x y)) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply omegaHaarCompletion_pair_ext o
  intro C
  have h := congrArg (omegaHaarCompletion_pair o C) (r234_F_plane o x y)
  unfold r234F at h
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_zero_right] at h ⊢
  exact (r237_alg_osc _ _ _).symm.trans h

theorem r237_oscillator_iterate (o : OmegaNode TreeN.zero) (n : TreeN) (x y : TreeR QStar) :
    omegaHaarCompletion_add o (r235Iter o (TreeN.succ (TreeN.succ n)) (r230Plane o x y))
      (r235Iter o n (r230Plane o x y)) =
      omegaHaarCompletion_scale o (omegaRealTwo*r234Cos) (r235Iter o (TreeN.succ n) (r230Plane o x y)) := by
  obtain ⟨a,b,h⟩ := r237_iter_plane_exists o n x y
  change omegaHaarCompletion_add o (r234T o (r234T o (r235Iter o n (r230Plane o x y))))
    (r235Iter o n (r230Plane o x y)) = omegaHaarCompletion_scale o (omegaRealTwo*r234Cos)
    (r234T o (r235Iter o n (r230Plane o x y)))
  rw [h]
  exact r237_oscillator_plane o a b

theorem r237_midpoint_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    omegaHaarCompletion_scale o (𝟙+r234Cos)
      (omegaHaarCompletion_difference o (r234T o (r230Plane o x y)) (r230Plane o x y)) =
    omegaHaarCompletion_scale o r234Sin
      (r230J o (omegaHaarCompletion_add o (r234T o (r230Plane o x y)) (r230Plane o x y))) := by
  rw [r234_T_plane,r237_plane_difference,r237_plane_add,r237_plane_scale,r230_J_plane,r237_plane_scale]
  have h1 := r237_alg_mid_x r234Cos r234Sin x y
  have h2 := r237_alg_mid_y r234Cos r234Sin x y
  rw [r234_rotation_unit,add_neg_cancel,zero_mul] at h1 h2
  rw [(LocalStar.sub_eq_zero_iff _ _).mp h1,(LocalStar.sub_eq_zero_iff _ _).mp h2]

theorem r237_midpoint_iterate (o : OmegaNode TreeN.zero) (n : TreeN) (x y : TreeR QStar) :
    omegaHaarCompletion_scale o (𝟙+r234Cos)
      (omegaHaarCompletion_difference o (r235Iter o (TreeN.succ n) (r230Plane o x y)) (r235Iter o n (r230Plane o x y))) =
    omegaHaarCompletion_scale o r234Sin (r230J o (omegaHaarCompletion_add o
      (r235Iter o (TreeN.succ n) (r230Plane o x y)) (r235Iter o n (r230Plane o x y)))) := by
  obtain ⟨a,b,h⟩ := r237_iter_plane_exists o n x y
  change omegaHaarCompletion_scale o (𝟙+r234Cos)
    (omegaHaarCompletion_difference o (r234T o (r235Iter o n (r230Plane o x y))) (r235Iter o n (r230Plane o x y))) =
    omegaHaarCompletion_scale o r234Sin (r230J o (omegaHaarCompletion_add o
      (r234T o (r235Iter o n (r230Plane o x y))) (r235Iter o n (r230Plane o x y))))
  rw [h]
  exact r237_midpoint_plane o a b

theorem r237_reverse_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r234Reverse o (r230Plane o x y) = r230Plane o (r234Cos*x+r234Sin*y) ((-r234Sin)*x+r234Cos*y) := by
  have h : r234T o (r230Plane o (r234Cos*x+r234Sin*y) ((-r234Sin)*x+r234Cos*y)) = r230Plane o x y := by
    rw [r234_T_plane]
    have h1 := r237_alg_reverse_x r234Cos r234Sin x y
    have h2 := r237_alg_reverse_y r234Cos r234Sin x y
    simp only [r234_rotation_unit,one_mul] at h1 h2
    rw [h1,h2]
  exact (congrArg (r234Reverse o) h).symm.trans (omegaHaarCompletion_responseStep_inverse o _ _ _)

theorem r237_signed_forward (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r230V o) (r234T o (r230Plane o 𝟙 𝟘)) = r234Sin := by
  rw [r234_T_plane]
  have h := omegaHaarSpectralPlane_pair_right o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes
    (r234Cos*𝟙 + -(r234Sin*𝟘)) (r234Sin*𝟙+r234Cos*𝟘)
  change omegaHaarCompletion_pair o (r230V o) (r230Plane o _ _) = _ at h
  refine h.trans ?_
  simp only [r230_W_pair_one o,mul_one,mul_zero,add_zero]

theorem r237_signed_reverse (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r230V o) (r234Reverse o (r230Plane o 𝟙 𝟘)) = -r234Sin := by
  rw [r237_reverse_plane]
  have h := omegaHaarSpectralPlane_pair_right o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes
    (r234Cos*𝟙+r234Sin*𝟘) ((-r234Sin)*𝟙+r234Cos*𝟘)
  change omegaHaarCompletion_pair o (r230V o) (r230Plane o _ _) = _ at h
  refine h.trans ?_
  simp only [r230_W_pair_one o,mul_one,mul_zero,add_zero]

end LocalStar.Rootless
