import Phase3_0083.SectorAnnihilator

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "coord" => r164EdgeCoord p
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "I" => r163EdgeUnit p e0
local notation "L" => p3bzRadialLimit p root b
local notation "R" => D (S (-𝟙) I) L
local notation "k" => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)))

def p3ckUnitFlow : H := S (TreeR.ofQ (-inv k)) R

def p3ckFlowTail : H := D (p3ckUnitFlow p root b) I

local notation "W" => p3ckUnitFlow p root b
local notation "T" => p3ckFlowTail p root b

theorem p3ck_unit_flow_incoming : coord W e0 = 𝟙 := by
  unfold p3ckUnitFlow r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left]
  change TreeR.ofQ (-inv k) * coord R e0 = 𝟙
  rw [p3cg_residual_incoming,← TreeR.ofQ_mul,neg_mul_neg,LocalStar.inv_mul_self (omegaNoteArity_branching_den_ne_zero b),TreeR.ofQ_one]

theorem p3ck_unit_flow_annihilator : P3cgNormalAnnihilator p root b W := by
  intro v hv
  unfold p3ckUnitFlow
  rw [omegaHaarCompletion_pair_scale_left,p3cb_radial_residual_selected_normal p root b v hv,mul_zero]

theorem p3ck_unit_flow_supported : P3cgSupported p root b W := by
  intro f hf
  unfold p3ckUnitFlow r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left]
  change TreeR.ofQ (-inv k) * coord R f = 𝟘
  rw [p3cg_residual_supported p root b f hf,mul_zero]

theorem p3ck_unit_flow_energy : E W W = TreeR.ofQ (inv k) := by
  unfold p3ckUnitFlow
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self p R,
    p3ca_radial_capacity_attained,← TreeR.ofQ_mul,← TreeR.ofQ_mul]
  rw [← mul_assoc,neg_mul_neg, mul_assoc,LocalStar.inv_mul_self (omegaNoteArity_branching_den_ne_zero b),mul_one]

theorem p3ck_tail_incoming : coord T e0 = 𝟘 := by
  unfold p3ckFlowTail r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,r163EdgeUnit_pair_self]
  change coord W e0 + -𝟙 = 𝟘
  rw [p3ck_unit_flow_incoming,add_neg_cancel]

theorem p3ck_tail_off_cut (f : OmegaOrientedEdge TreeN.zero)
    (hf : ∀ n, ¬ InL f (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n)) : coord T f = 𝟘 := by
  by_cases he : f = e0
  · rw [he]; exact p3ck_tail_incoming p root b
  · unfold p3ckFlowTail r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left,r163EdgeUnit_pair_distinct p e0 f he]
    change coord W f + -𝟘 = 𝟘
    rw [p3ck_unit_flow_supported p root b f (fun h => by
      cases h with
      | inl h => exact he h
      | inr h => obtain ⟨n,hn⟩ := h; exact hf n hn),neg_zero,add_zero]

theorem p3ck_tail_energy : E T T = TreeR.ofQ (inv k + -𝟙) := by
  have hwi : E W I = 𝟙 := p3ck_unit_flow_incoming p root b
  have hiw : E I W = 𝟙 := (omegaHaarCompletion_pair_comm p I W).trans hwi
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p W W I,
    omegaHaarCompletion_pair_difference_right p I W I,hwi,hiw,r163EdgeUnit_pair_self,add_neg_cancel,neg_zero,add_zero,
    p3ck_unit_flow_energy,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]

theorem p3ck_tail_selected (w : Word (Child (TreeN.succ (TreeN.succ b))))
    (a : Child (TreeN.succ (TreeN.succ b))) :
    coord T (omegaSelectedPrimitiveEdge TreeN.zero root w a) = TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ b) (Word.depth w)) := by
  let f := omegaSelectedPrimitiveEdge TreeN.zero root w a
  have hf : f ≠ e0 := by
    intro he
    exact p3ce_incoming_not_in_cut root b (TreeN.succ (Word.depth w)) (show InL e0 (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) (TreeN.succ (Word.depth w))) from by
      rw [← he]; exact omegaSectorEdgeCut_contains TreeN.zero root _ _ w a (TreeN.lt_succ_self _))
  unfold p3ckFlowTail r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change E W (r163EdgeUnit p f) + -E I (r163EdgeUnit p f) = _
  rw [r163EdgeUnit_pair_distinct p e0 f hf,neg_zero,add_zero]
  unfold p3ckUnitFlow
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,r163EdgeUnit_pair_distinct p e0 f hf,mul_zero,zero_add]
  change TreeR.ofQ (-inv k) * -coord L (omegaSelectedPrimitiveEdge TreeN.zero root w a) = _
  rw [p3cb_radial_limit_selected,← TreeR.ofQ_neg,← TreeR.ofQ_mul,neg_mul_neg,
    mul_comm (omegaGeometricVariationProfile (TreeN.succ b) (Word.depth w)) k,← mul_assoc,
    LocalStar.inv_mul_self (omegaNoteArity_branching_den_ne_zero b),one_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ckUnitFlow
#print axioms LocalStar.Rootless.p3ckFlowTail
#print axioms LocalStar.Rootless.p3ck_unit_flow_incoming
#print axioms LocalStar.Rootless.p3ck_unit_flow_annihilator
#print axioms LocalStar.Rootless.p3ck_unit_flow_supported
#print axioms LocalStar.Rootless.p3ck_unit_flow_energy
#print axioms LocalStar.Rootless.p3ck_tail_incoming
#print axioms LocalStar.Rootless.p3ck_tail_off_cut
#print axioms LocalStar.Rootless.p3ck_tail_energy
#print axioms LocalStar.Rootless.p3ck_tail_selected
