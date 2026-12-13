import Phase3_0050.EdgeProfiles
import Phase3_0006.ProfileLimit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "N" => r249NormSq b (Word.depth (x::ρ))

theorem p3ba_limit_edge_profile (w : Word TreeN) (c : TreeN) :
    r164EdgeCoord o L (omegaDescend TreeN.zero t w,c) =
      TreeR.ofQ (N * (r248Input b w + -r248Input b (c::w))) := by
  rw [r164EdgeCoord_drop]
  change (omegaHaarNamedEnergyCompletion_pinned o L).potential (omegaDescend TreeN.zero t w) +
    -(omegaHaarNamedEnergyCompletion_pinned o L).potential (omegaDescend TreeN.zero t (c::w)) = _
  rw [p3f_arity_limit_word_profile,p3f_arity_limit_word_profile,← mul_neg,← left_distrib,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem p3ba_limit_exit_zero (w : Word TreeN) (c : TreeN)
    (hf : (omegaSectorScan (r248Arity b) w).1 = false) :
    r164EdgeCoord o L (omegaDescend TreeN.zero t w,c) = 𝟘 := by
  rw [p3ba_limit_edge_profile]
  unfold r248Input r248Scan
  rw [omegaSectorScan_frozen _ _ _ hf,add_neg_cancel,mul_zero,TreeR.ofQ_zero]

theorem p3ba_limit_root_extra_zero (c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity b)) :
    r164EdgeCoord o L (t,c) = 𝟘 := by
  change r164EdgeCoord o L (omegaDescend TreeN.zero t [],c) = 𝟘
  rw [p3ba_limit_edge_profile]
  unfold r248Input r248Scan
  rw [omegaSectorScan_exit _ _ [] hc]
  change TreeR.ofQ (N * (inv (natCast (r248Arity b)) * (𝟙 + -𝟙) +
    -(inv (natCast (r248Arity b)) * (𝟙 + -𝟙)))) = 𝟘
  rw [add_neg_cancel,mul_zero,TreeR.ofQ_zero]

theorem p3ba_limit_pure_edge (w : R248Word b) (c : Child (r248Arity b)) :
    r164EdgeCoord o L (omegaSelectedWordNode TreeN.zero t w,c.idx) =
      TreeR.ofQ (N * -((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) *
        omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w)))) := by
  change r164EdgeCoord o L (omegaDescend TreeN.zero t (ArityEmbedding.wordOmega w),c.idx) = _
  rw [p3ba_limit_edge_profile]
  unfold r248Input r248Scan
  change TreeR.ofQ (N * (inv (natCast (r248Arity b)) * (𝟙 + -omegaNoteDecay (TreeN.succ b) (omegaSectorScan (r248Arity b) (ArityEmbedding.wordOmega w)).2) +
    -(inv (natCast (r248Arity b)) * (𝟙 + -omegaNoteDecay (TreeN.succ b) (omegaSectorScan (r248Arity b) (ArityEmbedding.wordOmega (c::w))).2)))) = _
  rw [omegaSectorScan_selected,omegaSectorScan_selected]
  apply congrArg TreeR.ofQ
  apply congrArg (fun z : QStar => N*z)
  let P : QStar := inv (natCast (r248Arity b))
  let a : QStar := natCast (TreeN.succ b) * P
  let r := omegaNoteDecay (TreeN.succ b) (Word.depth w)
  let s := omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w))
  have hp : P*r + -(P*s) = a*s := by
    have he := p3az_weighted_decay_drop b b (Word.depth w)
    rw [p3az_base_constant] at he
    exact he
  change P*(𝟙 + -r) + -(P*(𝟙 + -s)) = -(a*s)
  calc
    _ = -(P*r + -(P*s)) := by
      simp only [left_distrib,mul_one,mul_neg,neg_add,neg_neg]
      rw [add_add_add_comm,add_neg_cancel,zero_add]
    _ = _ := congrArg (fun z : QStar => -z) hp

theorem p3ba_branch_omitted (d : TreeN) (w : Word TreeN) (c j : TreeN)
    (hj : InL j w) (hlarge : ¬ TreeN.PathLT j (r248Arity d)) :
    r185OmitRegion (omegaDescend TreeN.zero t w,c) (r249Deep o b d (x::ρ)) := by
  intro n hn
  obtain ⟨v,a,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero t (r248Arity d) n _ hn
  have hw : w = ArityEmbedding.wordOmega v := omegaDescend_word_injective TreeN.zero t _ _ (congrArg Prod.fst he)
  have ha : (omegaSectorScan (r248Arity d) w).1 = true := by
    rw [hw,omegaSectorScan_selected]
  exact hlarge ((omegaSectorScan_active_iff (r248Arity d) w).mp ha j hj)

theorem p3ba_branch_stage_zero (d : TreeN) (w : Word TreeN) (c j : TreeN)
    (hj : InL j w) (hlarge : ¬ TreeN.PathLT j (r248Arity d)) :
    r164EdgeCoord o (p3bPathProjection o b d (x::ρ)) (omegaDescend TreeN.zero t w,c) = 𝟘 := by
  rw [r164EdgeCoord_drop]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero o _ _ _ (p3ba_branch_omitted o b x ρ d w c j hj hlarge)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ba_limit_edge_profile
#print axioms LocalStar.Rootless.p3ba_limit_exit_zero
#print axioms LocalStar.Rootless.p3ba_limit_root_extra_zero
#print axioms LocalStar.Rootless.p3ba_limit_pure_edge
#print axioms LocalStar.Rootless.p3ba_branch_omitted
#print axioms LocalStar.Rootless.p3ba_branch_stage_zero
