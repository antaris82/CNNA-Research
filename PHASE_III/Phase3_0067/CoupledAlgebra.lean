import Phase3_0067.CoupledElimination
import Rootless_Global.G657HaarHolonomyLieOperatorConnection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy PolyId Zorn

section
variable (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "w" => omegaStep TreeN.zero v c
local notation "e" => r163EdgeUnit p (v,c)
local notation "Nw" => p3boMarkedNormal p w ds
local notation "Cw" => p3bqOutgoingNormal p v c ds
local notation "t" => r164MarkedShellReciprocal ds
local notation "Fv" => r164EdgeProjection p (r164MarkedShellEdges v cs)
local notation "Qw" => p3boMarkedDefect p w ds
local notation "sc" => omegaHaarCompletion_scale p
local notation "ad" => omegaHaarCompletion_add p
local notation "df" => omegaHaarCompletion_difference p

def p3bqCoupledSym (U : H) : H :=
  df (sc omegaRealTwo (Fv (Qw (Fv U)))) (ad (Fv (Qw U)) (Qw (Fv U)))

private theorem mixed_cert : polyCheck
    (((vv i0 * vv i1) * vv i2 + (vv i0 * vv i1) * vv i2) +
      -((-(vv i0 * vv i3)) * vv i2 + (-(vv i0 * vv i1)) * vv i4))
    (vv i0 * ((vv i3 + vv i1) * vv i2 + vv i1 * (vv i4 + vv i2))) = true := by decide +kernel

theorem p3bq_coupled_sym_pair (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U Y : H) :
    E Y (p3bqCoupledSym p v c cs ds U) = t * (E U Cw * E Y e + E U e * E Y Cw) := by
  have hf : Fv (Qw (Fv U)) = sc (t * E U e) e := by
    rw [p3bq_retained_defect_forward p v c cs ds hc hd he,
      p3bo_retained_shell_child_normal p v c cs ds hc hd he,mul_neg,neg_neg] <;> rfl
  unfold p3bqCoupledSym
  rw [hf,p3bq_retained_defect_forward p v c cs ds hc hd he,
    p3bq_retained_defect_reverse p v c cs ds hc hd he,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,omegaRealTwo_mul_eq_add]
  unfold p3bqOutgoingNormal
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [t,E U e,E Y e,E U Nw,E Y Nw]) mixed_cert

end

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p

def p3bqSymAction (A B U : H) : H := r169Frame p A B (E U B) (E U A)

theorem p3bq_simple_outer (A B U : H) : r187OuterSkew p A B U = r175SimpleAction p A B U := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  unfold r175SimpleAction
  rw [p3b_outer_skew_pair,r169Frame_pair_right,omegaHaarCompletion_pair_comm p B U,
    omegaHaarCompletion_pair_comm p A U,neg_mul]

theorem p3bq_sym_frame_action (A B : H) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    p3bqSymAction p A B (r169Frame p A B x y) = r169Frame p A B y x := by
  obtain ⟨hx,hy⟩ := r174Frame_coord p A B h x y
  unfold p3bqSymAction
  rw [hx,hy]

theorem p3bq_simple_frame_action (A B : H) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r175SimpleAction p A B (r169Frame p A B x y) = r169Frame p A B y (-x) := by
  obtain ⟨hx,hy⟩ := r174Frame_coord p A B h x y
  unfold r175SimpleAction
  rw [hx,hy]

theorem p3bq_coupled_clifford_frame (A B : H) (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    (r175SimpleAction p A B (r175SimpleAction p A B (r169Frame p A B x y)) = r169Frame p A B (-x) (-y)) ∧
    (p3bqSymAction p A B (p3bqSymAction p A B (r169Frame p A B x y)) = r169Frame p A B x y) ∧
    (r175SimpleAction p A B (p3bqSymAction p A B (r169Frame p A B x y)) =
      omegaHaarCompletion_neg p (p3bqSymAction p A B (r175SimpleAction p A B (r169Frame p A B x y)))) := by
  refine ⟨?_,?_,?_⟩
  · rw [p3bq_simple_frame_action p A B h,p3bq_simple_frame_action p A B h]
  · rw [p3bq_sym_frame_action p A B h,p3bq_sym_frame_action p A B h]
  · rw [p3bq_sym_frame_action p A B h,p3bq_simple_frame_action p A B h,
      p3bq_simple_frame_action p A B h,p3bq_sym_frame_action p A B h]
    apply omegaHaarCompletion_pair_ext p
    intro Y
    simp only [r169Frame_pair_right,omegaHaarCompletion_pair_neg_right,neg_add,neg_mul,neg_neg]

end

private theorem sym_scale_cert : polyCheck
    (vv i0 * ((vv i1 * vv i2) * vv i3 + vv i4 * (vv i1 * vv i5)))
    (vv i1 * (vv i0 * (vv i2 * vv i3 + vv i4 * vv i5))) = true := by decide +kernel

theorem p3bq_coupled_sym_normalized (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p (r164MarkedShellReciprocal ds)
      (p3bqSymAction p (r163EdgeUnit p (v,c)) (omegaHaarCompletion_scale p r (p3bqOutgoingNormal p v c ds)) U) =
    omegaHaarCompletion_scale p r (p3bqCoupledSym p v c cs ds U) := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    p3bq_coupled_sym_pair p v c cs ds hc hd he]
  unfold p3bqSymAction
  rw [r169Frame_pair_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  exact polyCheck_sound (lookup [r164MarkedShellReciprocal ds,r,
    omegaHaarCompletion_pair p U (p3bqOutgoingNormal p v c ds),
    omegaHaarCompletion_pair p Y (r163EdgeUnit p (v,c)),
    omegaHaarCompletion_pair p U (r163EdgeUnit p (v,c)),
    omegaHaarCompletion_pair p Y (p3bqOutgoingNormal p v c ds)]) sym_scale_cert

theorem p3bq_coupled_simple_normalized (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p (r164MarkedShellReciprocal ds)
      (r175SimpleAction p (r163EdgeUnit p (v,c)) (omegaHaarCompletion_scale p r (p3bqOutgoingNormal p v c ds)) U) =
    omegaHaarCompletion_scale p r (p3bqCoupledSkew p v c cs ds U) := by
  rw [← p3bq_simple_outer]
  exact p3bq_coupled_skew_normalized p v c cs ds hc hd he r U

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bqCoupledSym
#print axioms LocalStar.Rootless.p3bq_coupled_sym_pair
#print axioms LocalStar.Rootless.p3bqSymAction
#print axioms LocalStar.Rootless.p3bq_simple_outer
#print axioms LocalStar.Rootless.p3bq_sym_frame_action
#print axioms LocalStar.Rootless.p3bq_simple_frame_action
#print axioms LocalStar.Rootless.p3bq_coupled_clifford_frame
#print axioms LocalStar.Rootless.p3bq_coupled_sym_normalized
#print axioms LocalStar.Rootless.p3bq_coupled_simple_normalized
