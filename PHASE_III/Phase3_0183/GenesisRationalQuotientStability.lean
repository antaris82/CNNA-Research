import Phase3_0181.GenesisComplementReconstruction
import Phase3_0180.GenesisResponseComplementAtlas
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open LocalStar.PolyId

/-! # Root-free quotient stability of two full complement reads (Claude host contribution, round 3.0182)

For a crossed R249 pair `(a, d)` with middle eigenvalue `l`, remove the common fixed part
`S = E1(P_a x)`. Then the two complement reads control the remaining state energy:

    (1 - t) E(x - S) <= E(Q_a x) + E(Q_d x)     whenever 0 <= l <= t^2 and t > 0.

The proof needs no square root: the crossing bound `E(P_d u) <= l E(u)` on the non-common part of
`ran P_a` is combined with `0 <= E(t v - P_d u)` and `0 <= E(u + v - (1+t) y)`, and the scalar
inequality is closed by one polynomial certificate and one positive cancellation.
`ffq_r249_lambda_le_third` proves `l <= 1/3` natively from `r249C_lambda_closed`, so `t = 7/12`
gives the uniform coefficient `5/12` for all arities, depths and anchors.
No `sqrt`, no choice, no new axiom. -/

theorem ffq_nonneg_of_le {x y : TreeR QStar} (h : x ≤ y) : (𝟘 : TreeR QStar) ≤ y + -x := by
  rw [TreeR.le_def] at h ⊢
  rw [neg_zero, add_zero]
  exact h

theorem ffq_le_of_nonneg {x y : TreeR QStar} (h : (𝟘 : TreeR QStar) ≤ y + -x) : x ≤ y := by
  rw [TreeR.le_def] at h ⊢
  rw [neg_zero, add_zero] at h
  exact h

theorem ffq_nonneg_add {a b : TreeR QStar} (ha : (𝟘 : TreeR QStar) ≤ a) (hb : (𝟘 : TreeR QStar) ≤ b) :
    (𝟘 : TreeR QStar) ≤ a + b := by
  rw [TreeR.le_def] at ha hb ⊢
  rw [neg_zero, add_zero] at ha hb ⊢
  exact TreeR.rnonneg_add ha hb

theorem ffq_nonneg_mul {a b : TreeR QStar} (ha : (𝟘 : TreeR QStar) ≤ a) (hb : (𝟘 : TreeR QStar) ≤ b) :
    (𝟘 : TreeR QStar) ≤ a * b := by
  rw [TreeR.le_def] at ha hb ⊢
  rw [neg_zero, add_zero] at ha hb ⊢
  exact TreeR.rnonneg_mul ha hb

theorem ffq_cancel {k g : TreeR QStar} (hk : (𝟘 : TreeR QStar) < k) (h : (𝟘 : TreeR QStar) ≤ k * g) :
    (𝟘 : TreeR QStar) ≤ g := by
  apply TreeR.le_of_not_lt
  intro hg
  have hm := TreeR.mul_lt_mul_of_pos_left hk hg
  rw [mul_zero] at hm
  exact TreeR.not_lt_of_le h hm

theorem ffq_one_add_pos {t : TreeR QStar} (ht : (𝟘 : TreeR QStar) < t) : (𝟘 : TreeR QStar) < 𝟙 + t :=
  (TreeR.pos_iff _).2 (TreeR.rpos_add ((TreeR.pos_iff _).1 (TreeR.zero_lt_one (K := QStar))) ((TreeR.pos_iff _).1 ht))

-- t, Ey, Eu, Ev, Ew, c
private theorem ffq_cert : polyCheck
    (((PE.var TreeN.zero)*((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.one+PE.one)*((PE.one+(PE.var TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.one+(PE.var TreeN.zero))*((PE.one+(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))))
      +((((PE.var TreeN.zero)*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))
      +(((PE.var TreeN.zero)*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))
    (((PE.var TreeN.zero)*(PE.one+(PE.var TreeN.zero)))*((((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-((PE.one+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))) = true := by
  decide +kernel

/-- Scalar core of the root-free quotient bound. -/
theorem ffq_scalar (t Ey Eu Ev Ew c : TreeR QStar) (ht : (𝟘 : TreeR QStar) < t)
    (h1 : (𝟘 : TreeR QStar) ≤ (t*(t*Ev) + -(t*c)) + -(t*c + -Ew))
    (h2 : Ew ≤ t*(t*Eu))
    (h3 : (𝟘 : TreeR QStar) ≤ ((Eu + Ev) + (𝟙+𝟙)*c) + -((𝟙+𝟙)*((𝟙+t)*(Eu + Ev))) + (𝟙+t)*((𝟙+t)*Ey)) :
    (𝟙 + -t) * Ey ≤ (Ey + -Eu) + (Ey + -Ev) := by
  apply ffq_le_of_nonneg
  apply ffq_cancel (TreeR.mul_pos ht (ffq_one_add_pos ht))
  have hs : (𝟘 : TreeR QStar) ≤ t*(((Eu + Ev) + (𝟙+𝟙)*c) + -((𝟙+𝟙)*((𝟙+t)*(Eu + Ev))) + (𝟙+t)*((𝟙+t)*Ey))
      + ((t*(t*Ev) + -(t*c)) + -(t*c + -Ew)) + (t*(t*Eu) + -Ew) :=
    ffq_nonneg_add (ffq_nonneg_add (ffq_nonneg_mul (TreeR.le_of_lt ht) h3) h1) (ffq_nonneg_of_le h2)
  rw [show t*(((Eu + Ev) + (𝟙+𝟙)*c) + -((𝟙+𝟙)*((𝟙+t)*(Eu + Ev))) + (𝟙+t)*((𝟙+t)*Ey))
      + ((t*(t*Ev) + -(t*c)) + -(t*c + -Ew)) + (t*(t*Eu) + -Ew) =
      (t*(𝟙+t))*(((Ey + -Eu) + (Ey + -Ev)) + -((𝟙 + -t)*Ey)) from
    polyCheck_sound (ρ := lookup [t,Ey,Eu,Ev,Ew,c]) ffq_cert] at hs
  exact hs

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "Cut" => OmegaHaarAnchorIndex

theorem ffq_angle_project (p : N) (a d : Cut) (z : H p) :
    omegaHaarAngle p a d (P p a z) = omegaHaarAngle p a d z := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_idem]

theorem ffq_E1_project (p : N) (a d : Cut) (l n : TreeR QStar) (z : H p) :
    r247E1 p a d l n (P p a z) = r247E1 p a d l n z := by
  unfold r247E1 r247Quad
  rw [ffq_angle_project,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]

theorem ffq_E1_difference (p : N) (a d : Cut) (l n : TreeR QStar) (x y : H p) :
    r247E1 p a d l n (D p x y) = D p (r247E1 p a d l n x) (r247E1 p a d l n y) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← r247C_E1_selfAdjoint,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    r247C_E1_selfAdjoint,r247C_E1_selfAdjoint]

theorem ffq_energy_le_of_selfAdjoint_idem (p : N) (f : H p → H p)
    (hs : ∀ u v, B p (f u) v = B p u (f v)) (hi : ∀ u, f (f u) = f u) (u : H p) :
    E p (f u) ≤ E p u := by
  apply ffq_le_of_nonneg
  have h := omegaHaarCompletion_energy_nonneg p (D p u (f u))
  have hm : B p u (f u) = E p (f u) := by
    rw [← omegaHaarCompletion_pair_self,← hi u,← hs,hi u]
  have hm' : B p (f u) u = E p (f u) := by
    rw [omegaHaarCompletion_pair_comm,hm]
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    hm,hm',omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
  rw [show E p u + -E p (f u) + -(E p (f u) + -E p (f u)) = E p u + -E p (f u) by
    rw [add_neg_cancel,neg_zero,add_zero]] at h
  exact h

-- t, Ey, Eu, Ev, Ew, c
private theorem ffq_cert3 : polyCheck
    (((((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) + -((PE.one + (PE.var TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + -(((PE.one + (PE.var TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.one + (PE.var TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) + -((PE.one + (PE.var TreeN.zero)) * ((PE.one + (PE.var TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))))))
    (((((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) + (PE.one + PE.one) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + -((PE.one + PE.one) * ((PE.one + (PE.var TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) + (PE.one + (PE.var TreeN.zero)) * ((PE.one + (PE.var TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero)))) = true := by
  decide +kernel

theorem ffq_pair_idem (p : N) (f : H p → H p)
    (hs : ∀ u v, B p (f u) v = B p u (f v)) (hi : ∀ u, f (f u) = f u) (u : H p) :
    B p u (f u) = E p (f u) := by
  rw [← omegaHaarCompletion_pair_self,← hi u,← hs,hi u]

/-- Generic root-free quotient bound for a pair of cuts with annihilating cubic and
normalisation `hn`; `y = x - E1(P_a x)` is the part outside the common fixed space. -/
theorem ffq_quotient_bound_core (p : N) (a d : Cut) (l n t : TreeR QStar)
    (hp : ∀ X : R174Vector p, r228AnglePoly p a d l X = Z p) (hn : n*((𝟙 + -l)*l) = 𝟙)
    (hl0 : (𝟘 : TreeR QStar) ≤ l) (hlt : l ≤ t*t) (ht : (𝟘 : TreeR QStar) < t) (x : H p) :
    (𝟙 + -t) * E p (D p x (r247E1 p a d l n (P p a x))) ≤
      E p (Q p a x) + E p (Q p d x) := by
  have hSa : P p a (r247E1 p a d l n (P p a x)) = r247E1 p a d l n (P p a x) :=
    r247C_E1_fixed p a d l n (P p a x)
  have hSd : P p d (r247E1 p a d l n (P p a x)) = r247E1 p a d l n (P p a x) :=
    r247_mode_one_Q_fixed p a d _ ⟨hSa,r247_E_one_eigen p a d l n hp (P p a x)⟩
  have hQa : Q p a x = Q p a (D p x (r247E1 p a d l n (P p a x))) := by
    rw [ff_chart_complement_difference,(ff_reconstruct_residual_zero_iff p a _).mpr hSa,
      p3gp_difference_zero_right]
  have hQd : Q p d x = Q p d (D p x (r247E1 p a d l n (P p a x))) := by
    rw [ff_chart_complement_difference,(ff_reconstruct_residual_zero_iff p d _).mpr hSd,
      p3gp_difference_zero_right]
  have hE1y : r247E1 p a d l n (D p x (r247E1 p a d l n (P p a x))) = Z p := by
    rw [ffq_E1_difference,r247C_E1_idem p a d l n hp hn,ffq_E1_project]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  rw [hQa,hQd]
  generalize D p x (r247E1 p a d l n (P p a x)) = y at hE1y ⊢
  -- u = P a y, v = P d y, w = P d u, c = <u,v>
  have hE1u : r247E1 p a d l n (P p a y) = Z p := by rw [ffq_E1_project]; exact hE1y
  have huy : B p (P p a y) y = E p (P p a y) := by
    rw [omegaHaarCompletion_pair_comm]
    exact ffq_pair_idem p (P p a) (omegaHaarCompletion_reminimize_selfAdjoint p a)
      (omegaHaarCompletion_reminimize_idem p a) y
  have hyu : B p y (P p a y) = E p (P p a y) := by rw [omegaHaarCompletion_pair_comm,huy]
  have hvy : B p (P p d y) y = E p (P p d y) := by
    rw [omegaHaarCompletion_pair_comm]
    exact ffq_pair_idem p (P p d) (omegaHaarCompletion_reminimize_selfAdjoint p d)
      (omegaHaarCompletion_reminimize_idem p d) y
  have hyv : B p y (P p d y) = E p (P p d y) := by rw [omegaHaarCompletion_pair_comm,hvy]
  have hwv : B p (P p d (P p a y)) (P p d y) = B p (P p a y) (P p d y) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
  have hvw : B p (P p d y) (P p d (P p a y)) = B p (P p a y) (P p d y) := by
    rw [omegaHaarCompletion_pair_comm,hwv]
  have hvu : B p (P p d y) (P p a y) = B p (P p a y) (P p d y) := omegaHaarCompletion_pair_comm _ _ _
  -- the crossing estimate E(w) <= t^2 E(u)
  have hw : E p (P p d (P p a y)) ≤ t*(t*E p (P p a y)) := by
    have hww : E p (P p d (P p a y)) = B p (P p a y) (omegaHaarAngle p a d (P p a y)) := by
      unfold omegaHaarAngle
      rw [omegaHaarCompletion_reminimize_idem,← omegaHaarCompletion_reminimize_selfAdjoint p a,
        omegaHaarCompletion_reminimize_idem,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    rw [hww,← r247_A_reconstruct p a d l n hn,hE1u,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_zero_right,add_zero,omegaHaarCompletion_pair_scale_right,
      ffq_pair_idem p (r247Emid p a d l n) (r247C_Emid_selfAdjoint p a d l n)
        (r247C_Emid_idem p a d l n hp hn)]
    have hm := TreeR.mul_le_mul_of_nonneg_left hl0
      (ffq_energy_le_of_selfAdjoint_idem p (r247Emid p a d l n) (r247C_Emid_selfAdjoint p a d l n)
        (r247C_Emid_idem p a d l n hp hn) (P p a y))
    have ht2 := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (P p a y)) hlt
    rw [mul_comm (E p (P p a y)) l,mul_comm (E p (P p a y)) (t*t),mul_assoc] at ht2
    exact TreeR.le_trans hm ht2
  have h1 := omegaHaarCompletion_energy_nonneg p
    (D p (omegaHaarCompletion_scale p t (P p d y)) (P p d (P p a y)))
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    hvw,hwv,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h1
  have h3 := omegaHaarCompletion_energy_nonneg p
    (D p (omegaHaarCompletion_add p (P p a y) (P p d y)) (omegaHaarCompletion_scale p (𝟙+t) y))
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at h3
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    huy,hyu,hvy,hyv] at h3
  simp only [hvu,omegaHaarCompletion_pair_self] at h3
  rw [show (((E p (P p a y) + B p (P p a y) (P p d y)) + (B p (P p a y) (P p d y) + E p (P p d y))) + -((𝟙 + t) * (E p (P p a y) + E p (P p d y)))) + -(((𝟙 + t) * E p (P p a y) + (𝟙 + t) * E p (P p d y)) + -((𝟙 + t) * ((𝟙 + t) * E p y))) = (((E p (P p a y) + E p (P p d y)) + (𝟙 + 𝟙) * B p (P p a y) (P p d y)) + -((𝟙 + 𝟙) * ((𝟙 + t) * (E p (P p a y) + E p (P p d y))))) + (𝟙 + t) * ((𝟙 + t) * E p y) from
    polyCheck_sound (ρ := lookup [t,E p y,E p (P p a y),E p (P p d y),E p (P p d (P p a y)),
      B p (P p a y) (P p d y)]) ffq_cert3] at h3
  have hpa := omegaHaarCompletion_reminimize_pythagoras p a y
  have hpd := omegaHaarCompletion_reminimize_pythagoras p d y
  have hqa : E p (Q p a y) = E p y + -E p (P p a y) := by
    rw [hpa,add_comm (E p (P p a y)) (E p (Q p a y)),add_assoc,add_neg_cancel,add_zero]
  have hqd : E p (Q p d y) = E p y + -E p (P p d y) := by
    rw [hpd,add_comm (E p (P p d y)) (E p (Q p d y)),add_assoc,add_neg_cancel,add_zero]
  rw [hqa,hqd]
  exact ffq_scalar t (E p y) (E p (P p a y)) (E p (P p d y)) (E p (P p d (P p a y)))
    (B p (P p a y) (P p d y)) ht h1 hw h3

-- nb, nd, L, q
private theorem ffq_cert_lam : polyCheck
    ((((PE.one+(PE.one+(PE.var TreeN.zero)))+PE.one)*((PE.one+(PE.one+(PE.var (TreeN.succ TreeN.zero))))+-PE.one))+-((PE.one+(PE.one+PE.one))*((((PE.one+(PE.one+(PE.var TreeN.zero)))+PE.one)*((PE.one+(PE.one+(PE.var (TreeN.succ TreeN.zero))))+-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))
    ((((PE.one+(PE.one+PE.one))+((PE.one+(PE.one+(PE.one+PE.one)))*(PE.var TreeN.zero)))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+(((PE.one+(PE.one+PE.one))*(((PE.one+(PE.one+(PE.var (TreeN.succ TreeN.zero))))+-(PE.one+(PE.one+(PE.var TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.one+(PE.one+PE.one))*((((PE.one+(PE.one+(PE.var (TreeN.succ TreeN.zero))))+-(PE.one+(PE.one+(PE.var TreeN.zero))))*(PE.one+-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+-((((PE.one+(PE.one+(PE.var TreeN.zero)))+PE.one)*((PE.one+(PE.one+(PE.var (TreeN.succ TreeN.zero))))+-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by
  decide +kernel

/-- Native rational bound `λ ≤ 1/3` for every R249 pair `b < d`. -/
theorem ffq_r249_lambda_le_third (b d k : TreeN) (hlt : TreeN.PathLT b d) :
    r249Lambda b d k ≤ 𝟙 * inv (𝟙+(𝟙+𝟙) : QStar) := by
  have hc := r249C_lambda_closed b d k
  change (((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))*r249Lambda b d k = (((𝟙+(𝟙+natCast (K := QStar) d))+-(𝟙+(𝟙+natCast (K := QStar) b)))*(𝟙+-(omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k))) at hc
  have hQP := TOField.le_of_lt (r249C_QmP_pos b d hlt)
  change (𝟘 : QStar) ≤ (𝟙+(𝟙+natCast (K := QStar) d))+-(𝟙+(𝟙+natCast (K := QStar) b)) at hQP
  have hb := TOField.natCast_nonneg (K := QStar) b
  have hd := TOField.natCast_nonneg (K := QStar) d
  have h3 : (𝟘 : QStar) < 𝟙+(𝟙+𝟙) := by decide +kernel
  have h4 : (𝟘 : QStar) ≤ 𝟙+(𝟙+(𝟙+𝟙)) := by decide +kernel
  have hA : (𝟘 : QStar) ≤ ((𝟙+(𝟙+𝟙))+((𝟙+(𝟙+(𝟙+𝟙)))*natCast (K := QStar) b))+(natCast (K := QStar) b*natCast (K := QStar) d) :=
    TOField.add_le_add (TOField.add_le_add (TOField.le_of_lt h3) (TOField.mul_nonneg h4 hb)) (TOField.mul_nonneg hb hd)
  have hB : (𝟘 : QStar) ≤ (𝟙+(𝟙+𝟙))*(((𝟙+(𝟙+natCast (K := QStar) d))+-(𝟙+(𝟙+natCast (K := QStar) b)))*
      (omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k)) :=
    TOField.mul_nonneg (TOField.le_of_lt h3) (TOField.mul_nonneg hQP (LocalStar.mul_self_nonneg _))
  have hsum := TOField.add_le_add hA hB
  rw [zero_add] at hsum
  have hx : (𝟘 : QStar) ≤ (((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))+-((𝟙+(𝟙+𝟙))*((((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))*r249Lambda b d k)) := by
    rw [show (((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))+-((𝟙+(𝟙+𝟙))*((((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))*r249Lambda b d k)) = (((𝟙+(𝟙+𝟙))+((𝟙+(𝟙+(𝟙+𝟙)))*natCast (K := QStar) b))+(natCast (K := QStar) b*natCast (K := QStar) d))+(((𝟙+(𝟙+𝟙))*(((𝟙+(𝟙+natCast (K := QStar) d))+-(𝟙+(𝟙+natCast (K := QStar) b)))*(omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k)))+((𝟙+(𝟙+𝟙))*((((𝟙+(𝟙+natCast (K := QStar) d))+-(𝟙+(𝟙+natCast (K := QStar) b)))*(𝟙+-(omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k)))+-((((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙))*r249Lambda b d k)))) from polyCheck_sound (ρ := lookup [natCast (K := QStar) b,natCast (K := QStar) d,r249Lambda b d k,
      omegaNoteDecay (TreeN.succ b) k]) ffq_cert_lam]
    rw [← hc,add_neg_cancel,mul_zero,add_zero]
    exact hsum
  have hm : (𝟘 : QStar) < (((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙)) := by
    have h1 := TOField.add_lt_add_of_le_of_lt (TOField.add_le_add (TOField.le_of_lt TOField.zero_lt_one)
      (TOField.add_le_add (TOField.le_of_lt TOField.zero_lt_one) hb)) (TOField.zero_lt_one (K := QStar))
    simp only [zero_add] at h1
    have h2 : (𝟘 : QStar) < (𝟙+(𝟙+natCast (K := QStar) d))+-𝟙 := by
      rw [add_comm,← add_assoc,neg_add_cancel,zero_add]
      exact TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right hd)
    exact TOField.mul_pos h1 h2
  have hle := TOField.le_of_sub_nonneg hx
  have h5 : (r249Lambda b d k*(𝟙+(𝟙+𝟙)))*(((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙)) ≤ 𝟙*(((𝟙+(𝟙+natCast (K := QStar) b))+𝟙)*((𝟙+(𝟙+natCast (K := QStar) d))+-𝟙)) := by
    rw [one_mul,mul_comm (r249Lambda b d k),mul_assoc,mul_comm (r249Lambda b d k)]
    exact hle
  have h6 := TOField.le_mul_inv_of_mul_le hm h5
  rw [one_mul,mul_inv_cancel' (LocalStar.ne_zero_of_pos hm)] at h6
  exact TOField.le_mul_inv_of_mul_le h3 h6

/-- `7/12`, the root-free stand-in for `sqrt(1/3)`. -/
def ffqSevenTwelfths : QStar := (𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+𝟙)))))) * inv ((𝟙+𝟙)*(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+𝟙))))))

theorem ffq_third_le_sq : 𝟙 * inv (𝟙+(𝟙+𝟙) : QStar) ≤ ffqSevenTwelfths * ffqSevenTwelfths := by
  decide +kernel

theorem ffq_seven_twelfths_pos : (𝟘 : QStar) < ffqSevenTwelfths := by
  decide +kernel

/-- **Root-free quotient stability for every crossed R249 pair.**
Removing the common fixed part `S = E1(P_a x)`, the two complement reads control the state energy
with the uniform rational coefficient `1 - 7/12 = 5/12`, for all arities, depths and anchors. -/
theorem ff_r249_quotient_five_twelfths (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    (𝟙 + -TreeR.ofQ ffqSevenTwelfths) *
        E o (D o x (r247E1 o (r249Base o b) (r249Deep o b d (c::w)) (r249CL b d (c::w)) (r249CN b d (c::w))
          (P o (r249Base o b) x))) ≤
      E o (Q o (r249Base o b) x) + E o (Q o (r249Deep o b d (c::w)) x) := by
  apply ffq_quotient_bound_core o (r249Base o b) (r249Deep o b d (c::w)) _ _ _
    (r249C_path_poly o b d (TreeN.le_of_lt hlt) c w) (r249C_normalizes b d hlt c w)
  · exact TreeR.ofQ_le_ofQ (r249C_lambda_nonneg b d (TreeN.le_of_lt hlt) _)
  · rw [← TreeR.ofQ_mul]
    exact TreeR.ofQ_le_ofQ (TOField.le_trans (ffq_r249_lambda_le_third b d _ hlt) ffq_third_le_sq)
  · exact TreeR.ofQ_lt_ofQ ffq_seven_twelfths_pos

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ffq_nonneg_of_le
#print axioms LocalStar.Rootless.ffq_le_of_nonneg
#print axioms LocalStar.Rootless.ffq_nonneg_add
#print axioms LocalStar.Rootless.ffq_nonneg_mul
#print axioms LocalStar.Rootless.ffq_cancel
#print axioms LocalStar.Rootless.ffq_one_add_pos
#print axioms LocalStar.Rootless.ffq_scalar
#print axioms LocalStar.Rootless.ffq_angle_project
#print axioms LocalStar.Rootless.ffq_E1_project
#print axioms LocalStar.Rootless.ffq_E1_difference
#print axioms LocalStar.Rootless.ffq_energy_le_of_selfAdjoint_idem
#print axioms LocalStar.Rootless.ffq_pair_idem
#print axioms LocalStar.Rootless.ffq_quotient_bound_core
#print axioms LocalStar.Rootless.ffq_r249_lambda_le_third
#print axioms LocalStar.Rootless.ffqSevenTwelfths
#print axioms LocalStar.Rootless.ffq_third_le_sq
#print axioms LocalStar.Rootless.ffq_seven_twelfths_pos
#print axioms LocalStar.Rootless.ff_r249_quotient_five_twelfths
