import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r247P (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) := omegaHaarCompletion_reminimize o a
abbrev r247T (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) := omegaHaarCompletion_responseStep o a d
abbrev r247I (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) := omegaHaarCompletion_responseIterate o a d
abbrev r247Three : TreeN := TreeN.succ (TreeN.succ TreeN.one)
abbrev r247Six : TreeN := r247Three+r247Three
abbrev r247L4 : TreeR QStar := TreeR.ofQ r240LambdaQ6
abbrev r247N4 : TreeR QStar := TreeR.ofQ (inv ((𝟙 + -r240LambdaQ6)*r240LambdaQ6))

local instance r247QDecEq : DecidableEq QStar := fun x y => decEqK x y

theorem r247_normalizes_four : r247N4*((𝟙 + -r247L4)*r247L4) = 𝟙 := by
  have hp : (𝟘 : QStar) < (𝟙 + -r240LambdaQ6)*r240LambdaQ6 := by decide +kernel
  have h := congrArg (TreeR.ofQ (K := QStar)) (inv_mul_cancel' (LocalStar.ne_zero_of_pos hp))
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] at h
  exact h

theorem r247_quad_fixed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 : TreeR QStar)
    (U : R174Vector o) (h : r247P o a U = U) :
    r247P o a (r247Quad o a d c0 c1 c2 U) = r247Quad o a d c0 c1 c2 U := by
  unfold r247Quad
  simp only [r247P,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarAngle_fixed_range,h]

theorem r247_mode_zero_Q_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟘 U) : r247P o d U = omegaHaarCompletion_zero o := by
  apply (omegaHaarCompletion_pair_definite o _).mp
  change omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o d U) (omegaHaarCompletion_reminimize o d U) = 𝟘
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
    omegaHaarAngleMode_pair_projector o a d 𝟘 U h,zero_mul]

theorem r247_mode_one_Q_fixed (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟙 U) : r247P o d U = U := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply (omegaHaarCompletion_pair_definite o _).mp
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right]
  have hq : omegaHaarCompletion_pair o U (r247P o d U) = omegaHaarCompletion_pair o U U := by
    change omegaHaarCompletion_pair o U (omegaHaarCompletion_reminimize o d U) = _
    rw [omegaHaarAngleMode_pair_projector o a d 𝟙 U h,one_mul]
  have hs : omegaHaarCompletion_pair o (r247P o d U) U = omegaHaarCompletion_pair o U U :=
    (omegaHaarCompletion_pair_comm o _ _).trans hq
  have ht : omegaHaarCompletion_pair o (r247P o d U) (r247P o d U) = omegaHaarCompletion_pair o U U := by
    change omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o d U) (omegaHaarCompletion_reminimize o d U) = _
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    exact hq
  simp only [hq,hs,ht,add_neg_cancel,neg_zero,add_zero]

theorem r247_iter_adjoint (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r247I o a d n X) Y = omegaHaarCompletion_pair o X (r247I o d a n Y) := by
  have h := omegaHaarCompletion_responseIterate_pair o a d n X (r247I o d a n Y)
  have hi : r247I o a d n (r247I o d a n Y) = Y := omegaHaarCompletion_responseIterate_inverse o d a n Y
  change omegaHaarCompletion_pair o (r247I o a d n X) (r247I o a d n (r247I o d a n Y)) = _ at h
  rw [hi] at h
  exact h

theorem r247_iter_add_vec (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X Y : R174Vector o) :
    r247I o a d n (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (r247I o a d n X) (r247I o a d n Y) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r247_iter_adjoint o d a n C,omegaHaarCompletion_pair_add_right,
    r247_iter_adjoint o d a n C X,r247_iter_adjoint o d a n C Y,omegaHaarCompletion_pair_add_right]

theorem r247_iter_scale (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : R174Vector o) (s : TreeR QStar) :
    r247I o a d n (omegaHaarCompletion_scale o s X) = omegaHaarCompletion_scale o s (r247I o a d n X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r247_iter_adjoint o d a n C,omegaHaarCompletion_pair_scale_right,r247_iter_adjoint o d a n C X,
    omegaHaarCompletion_pair_scale_right]

theorem r247_iter_neg (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : R174Vector o) :
    r247I o a d n (omegaHaarCompletion_neg o X) = omegaHaarCompletion_neg o (r247I o a d n X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [← r247_iter_adjoint o d a n C,omegaHaarCompletion_pair_neg_right,r247_iter_adjoint o d a n C X,
    omegaHaarCompletion_pair_neg_right]

theorem r247_iter_difference (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X Y : R174Vector o) :
    r247I o a d n (omegaHaarCompletion_difference o X Y) = omegaHaarCompletion_difference o (r247I o a d n X) (r247I o a d n Y) := by
  unfold omegaHaarCompletion_difference
  rw [r247_iter_add_vec,r247_iter_neg]

theorem r247_neg_neg (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_neg o (omegaHaarCompletion_neg o X) = X := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem r247_step_zero_mode (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟘 U) : r247T o a d U = omegaHaarCompletion_neg o U := by
  unfold r247T omegaHaarCompletion_responseStep
  rw [r234_reflection_zero_mode o d U (r247_mode_zero_Q_zero o a d U h)]
  apply r234_reflection_fixed
  rw [omegaHaarCompletion_reminimize_neg,h.1]

theorem r247_step_one_mode (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟙 U) : r247T o a d U = U := by
  unfold r247T omegaHaarCompletion_responseStep
  rw [r234_reflection_fixed o d U (r247_mode_one_Q_fixed o a d U h)]
  exact r234_reflection_fixed o a U h.1

theorem r247_three_zero_mode (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟘 U) : r247I o a d r247Three U = omegaHaarCompletion_neg o U := by
  have h1 : r247I o a d TreeN.one U = omegaHaarCompletion_neg o U := r247_step_zero_mode o a d U h
  have h2 : r247I o a d (TreeN.succ TreeN.one) U = U := by
    change r247I o a d TreeN.one (r247I o a d TreeN.one U) = U
    rw [h1,r247_iter_neg,h1,r247_neg_neg]
  change r247I o a d TreeN.one (r247I o a d (TreeN.succ TreeN.one) U) = _
  rw [h2,h1]

theorem r247_three_one_mode (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d 𝟙 U) : r247I o a d r247Three U = U := by
  change r247T o a d (r247T o a d (r247T o a d U)) = U
  simp only [r247_step_one_mode o a d U h]

theorem r247_three_quarter_mode (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R174Vector o)
    (h : OmegaHaarAngleMode o a d r247L4 U) : r247I o a d r247Three U = U := by
  let r := r240RationalNormalizer r240LambdaQ6
  have hr := r243_senary_normalizes
  have he := r240_mode_iterate o a d r247L4 r U h hr r247Three r173RotationOne
  have hc : r240Powers (r240ModeCoord r247L4 r) r247Three = r173RotationOne := by
    change r173RotationMul (r240ModeCoord r247L4 r) (r173RotationMul (r240ModeCoord r247L4 r)
      (r173RotationMul (r240ModeCoord r247L4 r) r173RotationOne)) = r173RotationOne
    rw [r173Rotation_mul_one]
    exact r240_order_three_cube _ (r240_mode_coord_unit _ _ hr) (r240_q6_trace r)
  rw [hc,r173Rotation_mul_one] at he
  change r247I o a d r247Three (omegaHaarSpectralPlane o a d r U 𝟙 𝟘) = omegaHaarSpectralPlane o a d r U 𝟙 𝟘 at he
  unfold omegaHaarSpectralPlane at he
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at he
  exact he

theorem r247_three_fixed_range (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d r247L4 X = omegaHaarCompletion_zero o)
    (U : R174Vector o) (hU : r247P o a U = U) : r247P o a (r247I o a d r247Three U) = r247I o a d r247Three U := by
  let Z := r247E0 o a d r247L4 r247N4 U
  let M := r247Emid o a d r247L4 r247N4 U
  let O := r247E1 o a d r247L4 r247N4 U
  have hzP : r247P o a Z = Z := by
    dsimp only [Z,r247E0]
    exact r247_quad_fixed o a d _ _ _ U hU
  have hmP : r247P o a M = M := by
    dsimp only [M,r247Emid]
    exact r247_quad_fixed o a d _ _ _ U hU
  have hoP : r247P o a O = O := by
    dsimp only [O,r247E1]
    exact r247_quad_fixed o a d _ _ _ U hU
  have hz : OmegaHaarAngleMode o a d 𝟘 Z := ⟨hzP,r247_E_zero_eigen o a d _ _ hp r247_normalizes_four U⟩
  have hm : OmegaHaarAngleMode o a d r247L4 M := ⟨hmP,r247_E_middle_eigen o a d _ _ hp U⟩
  have ho : OmegaHaarAngleMode o a d 𝟙 O := ⟨hoP,r247_E_one_eigen o a d _ _ hp U⟩
  have hs : omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M O) = U := r247_E_sum o a d _ _ U
  have he := congrArg (r247I o a d r247Three) hs
  change r247I o a d r247Three (omegaHaarCompletion_add o Z (omegaHaarCompletion_add o M O)) = _ at he
  rw [r247_iter_add_vec,r247_iter_add_vec,r247_three_zero_mode o a d Z hz,r247_three_quarter_mode o a d M hm,
    r247_three_one_mode o a d O ho] at he
  rw [← he]
  change omegaHaarCompletion_reminimize o a (omegaHaarCompletion_add o (omegaHaarCompletion_neg o Z)
    (omegaHaarCompletion_add o M O)) = _
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_neg,hz.1,omegaHaarCompletion_reminimize_add,hm.1,ho.1]

theorem r247_reflection_iter_reverse (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_reflection o a (r247I o a d n X) = r247I o d a n (omegaHaarCompletion_reflection o a X) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_reflection o a (r247T o a d (r247I o a d n X)) =
      r247T o d a (r247I o d a n (omegaHaarCompletion_reflection o a X))
    have he (Y : R174Vector o) : omegaHaarCompletion_reflection o a (r247T o a d Y) =
        r247T o d a (omegaHaarCompletion_reflection o a Y) := by
      unfold r247T omegaHaarCompletion_responseStep
      rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution]
    exact (he _).trans (congrArg (r247T o d a) ih)

theorem r247_three_reverse_on_range (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d r247L4 X = omegaHaarCompletion_zero o)
    (U : R174Vector o) (hU : r247P o a U = U) : r247I o d a r247Three U = r247I o a d r247Three U := by
  have h := r247_reflection_iter_reverse o a d r247Three U
  rw [r234_reflection_fixed o a U hU,r234_reflection_fixed o a _ (r247_three_fixed_range o a d hp U hU)] at h
  exact h.symm

theorem r247_three_commutes_P (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d r247L4 X = omegaHaarCompletion_zero o) (X : R174Vector o) :
    r247P o a (r247I o a d r247Three X) = r247I o a d r247Three (r247P o a X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  have hc : r247P o a (r247P o a C) = r247P o a C := omegaHaarCompletion_reminimize_idem o a C
  have hx : r247P o a (r247P o a X) = r247P o a X := omegaHaarCompletion_reminimize_idem o a X
  have hrc : r247P o a (r247I o d a r247Three (r247P o a C)) = r247I o d a r247Three (r247P o a C) := by
    rw [r247_three_reverse_on_range o a d hp _ hc]
    exact r247_three_fixed_range o a d hp _ hc
  calc
    _ = omegaHaarCompletion_pair o (r247P o a C) (r247I o a d r247Three X) := (omegaHaarCompletion_reminimize_selfAdjoint o a C _).symm
    _ = omegaHaarCompletion_pair o (r247I o d a r247Three (r247P o a C)) X := (r247_iter_adjoint o d a r247Three _ X).symm
    _ = omegaHaarCompletion_pair o (r247I o d a r247Three (r247P o a C)) (r247P o a X) := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,
        show omegaHaarCompletion_reminimize o a (r247I o d a r247Three (r247P o a C)) =
          r247I o d a r247Three (r247P o a C) from hrc]
    _ = omegaHaarCompletion_pair o (r247P o a C) (r247I o a d r247Three (r247P o a X)) := r247_iter_adjoint o d a r247Three _ _
    _ = _ := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint]
      exact congrArg (omegaHaarCompletion_pair o C) (r247_three_fixed_range o a d hp _ hx)

theorem r247_period_six_of_cubic (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hp : ∀ X : R174Vector o, r228AnglePoly o a d r247L4 X = omegaHaarCompletion_zero o) (X : R174Vector o) :
    r247I o a d r247Six X = X := by
  have hc (Y : R174Vector o) : omegaHaarCompletion_reflection o a (r247I o a d r247Three Y) =
      r247I o a d r247Three (omegaHaarCompletion_reflection o a Y) := by
    unfold omegaHaarCompletion_reflection
    rw [r247_iter_difference,r247_iter_scale]
    change omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (r247P o a (r247I o a d r247Three Y))) _ =
      omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (r247I o a d r247Three (r247P o a Y))) _
    rw [r247_three_commutes_P o a d hp Y]
  have h := (hc (omegaHaarCompletion_reflection o a X)).symm.trans
    (r247_reflection_iter_reverse o a d r247Three (omegaHaarCompletion_reflection o a X))
  rw [omegaHaarCompletion_reflection_involution] at h
  change omegaHaarCompletion_responseIterate o a d (r247Three+r247Three) X = X
  rw [omegaHaarCompletion_responseIterate_add]
  change r247I o a d r247Three (r247I o a d r247Three X) = X
  exact (congrArg (r247I o a d r247Three) h).trans (omegaHaarCompletion_responseIterate_inverse o d a r247Three X)

end LocalStar.Rootless
