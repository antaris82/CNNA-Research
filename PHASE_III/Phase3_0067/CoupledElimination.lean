import Phase3_0065.AdjacentDefect
import Phase3_0006.ComplexLie
import Rootless_Global.G632HaarPositiveRationalSquareRoot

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
local notation "t" => r164MarkedShellReciprocal ds
local notation "Fv" => r164EdgeProjection p (r164MarkedShellEdges v cs)
local notation "Qw" => p3boMarkedDefect p w ds
local notation "sc" => omegaHaarCompletion_scale p
local notation "ad" => omegaHaarCompletion_add p
local notation "df" => omegaHaarCompletion_difference p

def p3bqOutgoingNormal : H := ad Nw e

theorem p3bq_incoming_normal_pair (hd : NodupL ds) : E Nw e = -𝟙 := by
  change r164EdgeCoord p Nw (v,c) = -𝟙
  rw [p3bo_marked_normal_coord_in p w ds hd _ (Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm)]
  unfold r164MarkedShellSign
  rw [ite_eq_left (omegaChildStar_parentEdge TreeN.zero v c).symm]

theorem p3bq_outgoing_orthogonal (hd : NodupL ds) : E (p3bqOutgoingNormal p v c ds) e = 𝟘 := by
  unfold p3bqOutgoingNormal
  rw [omegaHaarCompletion_pair_add_left,p3bq_incoming_normal_pair p v c ds hd,r163EdgeUnit_pair_self,neg_add_cancel]

theorem p3bq_outgoing_norm (hd : NodupL ds) : E (p3bqOutgoingNormal p v c ds) (p3bqOutgoingNormal p v c ds) =
    TreeR.ofQ (natCast (countL ds)) := by
  unfold p3bqOutgoingNormal
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_comm p e Nw,p3bq_incoming_normal_pair p v c ds hd,
    r163EdgeUnit_pair_self,neg_add_cancel,add_zero]
  change E (r164ShellNormal p (r164MarkedShellEdges w ds) (r164MarkedShellSign w))
    (r164ShellNormal p (r164MarkedShellEdges w ds) (r164MarkedShellSign w)) + -𝟙 = _
  rw [r164ShellNormal_sq p _ (r164MarkedShell_nodup w ds hd),
    SComplex.sumRL_congr _ (fun f _ => r164MarkedShellSign_sq w f),r164RealSumOnes,r164MarkedShell_count]
  change TreeR.ofQ ((𝟙 : QStar) + natCast (countL ds)) + -𝟙 = _
  rw [TreeR.ofQ_add,TreeR.ofQ_one,add_comm (𝟙 : TreeR QStar),add_assoc,add_neg_cancel,add_zero]

theorem p3bq_retained_defect_forward (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U : H) :
    Fv (Qw U) = sc (-(t * E U Nw)) e := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [← r164EdgeProjection_selfAdjoint p (r164MarkedShellEdges v cs) Y]
  change E (Fv Y) (sc (t * E U Nw) Nw) = _
  rw [omegaHaarCompletion_pair_scale_right,p3bo_retained_shell_child_normal p v c cs ds hc hd he,
    omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul] <;> rfl

theorem p3bq_retained_defect_reverse (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U : H) :
    Qw (Fv U) = sc (-(t * E U e)) Nw := by
  change sc (t * E (Fv U) Nw) Nw = _
  rw [p3bo_retained_shell_child_normal p v c cs ds hc hd he,mul_neg] <;> rfl

def p3bqCoupledSkew (U : H) : H := df (Qw (Fv U)) (Fv (Qw U))

private theorem skew_cert : polyCheck
    ((-(vv i0 * vv i1)) * vv i2 + -((-(vv i0 * vv i3)) * vv i4))
    (vv i0 * (vv i3 * vv i4 + -(vv i1 * vv i2))) = true := by decide +kernel

theorem p3bq_coupled_skew_outer (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U : H) :
    p3bqCoupledSkew p v c cs ds U = sc t (r187OuterSkew p e Nw U) := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  unfold p3bqCoupledSkew
  rw [p3bq_retained_defect_forward p v c cs ds hc hd he,
    p3bq_retained_defect_reverse p v c cs ds hc hd he,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,p3b_outer_skew_pair,
    omegaHaarCompletion_pair_comm p Nw U,omegaHaarCompletion_pair_comm p e U]
  exact polyCheck_sound (lookup [t,E U e,E Y Nw,E U Nw,E Y e]) skew_cert

private theorem normalize_cert : polyCheck
    ((vv i0 * (vv i1 + vv i2)) * vv i3 + -(vv i2 * (vv i0 * (vv i4 + vv i3))))
    (vv i0 * (vv i1 * vv i3 + -(vv i2 * vv i4))) = true := by decide +kernel

theorem p3bq_outgoing_skew_scale (r : TreeR QStar) (U : H) :
    r187OuterSkew p e (sc r (p3bqOutgoingNormal p v c ds)) U = sc r (r187OuterSkew p e Nw U) := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [p3b_outer_skew_pair,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,p3b_outer_skew_pair]
  unfold p3bqOutgoingNormal
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [r,E Nw U,E e U,E Y e,E Y Nw]) normalize_cert

theorem p3bq_coupled_skew_normalized (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (r : TreeR QStar) (U : H) :
    sc t (r187OuterSkew p e (sc r (p3bqOutgoingNormal p v c ds)) U) =
      sc r (p3bqCoupledSkew p v c cs ds U) := by
  rw [p3bq_outgoing_skew_scale p v c ds,p3bq_coupled_skew_outer p v c cs ds hc hd he,
    omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm t r]

theorem p3bq_coupled_frame_exists (hd : NodupL ds) (hb : TreeN.PathLT TreeN.zero (countL ds)) :
    ∃ r : TreeR QStar, 𝟘 < r ∧ r170OrthonormalFrame p e (sc r (p3bqOutgoingNormal p v c ds)) := by
  obtain ⟨r,hr,hn⟩ := r172PositiveQ_normalizer 𝟙 (natCast (countL ds))
    (zero_lt_one (K := QStar)) (natCast_pos hb)
  rw [TreeR.ofQ_one] at hn
  refine ⟨r,hr,r163EdgeUnit_pair_self p (v,c),?_,?_⟩
  · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      p3bq_outgoing_norm p v c ds hd,← mul_assoc,hn]
  · rw [omegaHaarCompletion_pair_scale_left,p3bq_outgoing_orthogonal p v c ds hd,mul_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bqOutgoingNormal
#print axioms LocalStar.Rootless.p3bq_incoming_normal_pair
#print axioms LocalStar.Rootless.p3bq_outgoing_orthogonal
#print axioms LocalStar.Rootless.p3bq_outgoing_norm
#print axioms LocalStar.Rootless.p3bq_retained_defect_forward
#print axioms LocalStar.Rootless.p3bq_retained_defect_reverse
#print axioms LocalStar.Rootless.p3bqCoupledSkew
#print axioms LocalStar.Rootless.p3bq_coupled_skew_outer
#print axioms LocalStar.Rootless.p3bq_outgoing_skew_scale
#print axioms LocalStar.Rootless.p3bq_coupled_skew_normalized
#print axioms LocalStar.Rootless.p3bq_coupled_frame_exists
