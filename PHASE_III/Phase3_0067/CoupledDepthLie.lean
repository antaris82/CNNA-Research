import Phase3_0067.CoupledAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p

theorem p3bq_outer_bracket_chain (A B C D X : H)
    (hac : E A C = 𝟘) (had : E A D = 𝟘) (hbc : E B C = 𝟙) (hbd : E B D = 𝟘) :
    omegaHaarOperatorBracket p (r187OuterSkew p A B) (r187OuterSkew p C D) X = r187OuterSkew p A D X := by
  have hca := (omegaHaarCompletion_pair_comm p C A).trans hac
  have hda := (omegaHaarCompletion_pair_comm p D A).trans had
  have hcb := (omegaHaarCompletion_pair_comm p C B).trans hbc
  have hdb := (omegaHaarCompletion_pair_comm p D B).trans hbd
  apply omegaHaarCompletion_pair_ext p
  intro Y
  unfold omegaHaarOperatorBracket
  rw [omegaHaarCompletion_pair_difference_right,
    p3b_outer_skew_pair p A B Y (r187OuterSkew p C D X),
    p3b_outer_skew_pair p C D Y (r187OuterSkew p A B X),
    p3b_outer_skew_pair p C D B X,p3b_outer_skew_pair p C D A X,
    p3b_outer_skew_pair p A B D X,p3b_outer_skew_pair p A B C X,
    p3b_outer_skew_pair p A D Y X]
  simp only [hac,had,hbc,hbd,hca,hda,hcb,hdb,mul_zero,mul_one,zero_mul,neg_zero,zero_add,add_zero,neg_mul,neg_neg]

end

section
variable (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
local notation "E" => omegaHaarCompletion_pair p
local notation "w" => omegaStep TreeN.zero v c
local notation "z" => omegaStep TreeN.zero w d
local notation "e0" => r163EdgeUnit p (v,c)
local notation "e1" => r163EdgeUnit p (w,d)
local notation "N0" => p3boMarkedNormal p w ds
local notation "N1" => p3boMarkedNormal p z es
local notation "C0" => p3bqOutgoingNormal p v c ds
local notation "C1" => p3bqOutgoingNormal p w d es

theorem p3bq_depth_cross (hd : NodupL ds) (he : NodupL es) (hh : InL d ds) :
    E e0 e1 = 𝟘 ∧ E e0 C1 = 𝟘 ∧ E C0 e1 = 𝟙 ∧ E C0 C1 = 𝟘 := by
  have hne : (w,d) ≠ (v,c) := fun h => omega_step_ne_self TreeN.zero v c (congrArg Prod.fst h)
  have h01 : E e0 e1 = 𝟘 := r163EdgeUnit_pair_distinct p (v,c) (w,d) hne
  have hp : (w,d) ≠ (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) := by
    rw [omegaChildStar_parentEdge TreeN.zero v c]
    exact hne
  have hn0 : E N0 e1 = 𝟙 := by
    change r164EdgeCoord p N0 (w,d) = 𝟙
    rw [p3bo_marked_normal_coord_in p w ds hd _ (Or.inr (inL_mapL (fun a => (w,a)) hh))]
    unfold r164MarkedShellSign
    rw [ite_eq_right hp]
  have hnot : ¬ InL (v,c) (r164MarkedShellEdges z es) := by
    intro h
    exact hne.symm (r164MarkedShell_adjacent_overlap w d ds es (v,c)
      (Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm) h)
  have hn1 : E N1 e0 = 𝟘 := p3bo_marked_normal_coord_out p z es he _ hnot
  have h0n : E e0 N1 = 𝟘 := (omegaHaarCompletion_pair_comm p e0 N1).trans hn1
  have hnn : E N0 N1 = -𝟙 := p3bo_adjacent_normal_pair p w d ds es hd he hh
  refine ⟨h01,?_,?_,?_⟩
  · unfold p3bqOutgoingNormal
    rw [omegaHaarCompletion_pair_add_right,h0n,h01,zero_add]
  · unfold p3bqOutgoingNormal
    rw [omegaHaarCompletion_pair_add_left,hn0,h01,add_zero]
  · unfold p3bqOutgoingNormal
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      hnn,hn0,h0n,h01,neg_add_cancel,zero_add,zero_add]

theorem p3bq_depth_lie (hd : NodupL ds) (he : NodupL es) (hh : InL d ds)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarOperatorBracket p (r187OuterSkew p e0 C0) (r187OuterSkew p e1 C1) X = r187OuterSkew p e0 C1 X := by
  obtain ⟨ha,hb,hc,hd'⟩ := p3bq_depth_cross p v c d ds es hd he hh
  exact p3bq_outer_bracket_chain p e0 C0 e1 C1 X ha hb hc hd'

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bq_outer_bracket_chain
#print axioms LocalStar.Rootless.p3bq_depth_cross
#print axioms LocalStar.Rootless.p3bq_depth_lie
