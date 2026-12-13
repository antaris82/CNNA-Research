import Phase3_0109.NestedIncrement
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => omegaHaarCompletion_pair o
local notation "η" => r249Eta o b

theorem p3dh_eta_descendant_pair (w t : R248Word b) :
    H (η w) (η (appL t w)) = TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r249NormSq b (Word.depth w)) := by
  induction t with
  | nil =>
    change H (η w) (η w) = TreeR.ofQ 𝟙 * TreeR.ofQ (r249NormSq b (Word.depth w))
    rw [r249_eta_norm,TreeR.ofQ_one,one_mul]
  | cons x t ih =>
    have hz : H (η w) (r249Eval o b (appL t w) x) = 𝟘 := by
      apply r249_eta_pair_off o b w (appL t w) _ (r249_amp_balanced b x)
      intro h
      obtain ⟨s,c,hs⟩ := h
      exact r249_ne_ext b w s c t hs.symm
    change H (η w) (η (x::appL t w)) = _
    rw [r249_eta_cons,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih,hz,add_zero,← mul_assoc,← TreeR.ofQ_mul] <;> rfl

variable (d : TreeN) (h : TreeN.PathLE b d)
local notation "P" => omegaHaarCompletion_reminimize o (r249Base o b)
local notation "Π" => r249Profile o b d h
local notation "D" => omegaHaarCompletion_difference o
local notation "C" => TreeR.ofQ (r248CEnergy b d)

theorem p3dh_projected_profile_pair (w t : R248Word b) (c : Child (r248Arity b)) :
    H (P (Π (c::w))) (P (Π (appL t (c::w)))) =
      C * (C * (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r249NormSq b (Word.depth (c::w))))) := by
  have hn := r249_profile_projection o b d h [] c w
  change P (Π (c::w)) = omegaHaarCompletion_scale o C (η (c::w)) at hn
  have hf := r249_profile_projection o b d h t c w
  rw [appL_assoc] at hf
  change P (Π (appL t (c::w))) = omegaHaarCompletion_scale o C (η (appL t (c::w))) at hf
  rw [hn,hf,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,p3dh_eta_descendant_pair]

theorem p3dh_residual_gram (w t : R248Word b) (c : Child (r248Arity b))
    (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a (r249Base o b)) :
    H (D (Π (c::w)) (P (Π (c::w)))) (D (Π (appL t (c::w))) (omegaHaarCompletion_reminimize o a (Π (appL t (c::w))))) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * C +
      -(C * (C * (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r249NormSq b (Word.depth (c::w)))))) := by
  rw [p3dg_nested_residual_pair o _ a ha,p3df_profile_pair_descendant o b d h w t c]
  have he : H (P (Π (c::w))) (Π (appL t (c::w))) = H (P (Π (c::w))) (P (Π (appL t (c::w)))) := by
    calc
      _ = H (P (P (Π (c::w)))) (Π (appL t (c::w))) := by rw [omegaHaarCompletion_reminimize_idem]
      _ = _ := omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o b) (P (Π (c::w))) (Π (appL t (c::w)))
  rw [he,p3dh_projected_profile_pair o b d h w t c]

theorem p3dh_residual_gram_rebase (z : OmegaNode TreeN.zero) (w t : R248Word b) (c : Child (r248Arity b))
    (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a (r249Base o b)) :
    omegaHaarCompletion_pair z
      (omegaHaarCompletion_rebase o z (D (Π (c::w)) (P (Π (c::w)))))
      (omegaHaarCompletion_rebase o z (D (Π (appL t (c::w))) (omegaHaarCompletion_reminimize o a (Π (appL t (c::w)))))) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * C +
      -(C * (C * (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r249NormSq b (Word.depth (c::w)))))) := by
  rw [r252_rebase_pair,p3dh_residual_gram o b d h w t c a ha]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dh_eta_descendant_pair
#print axioms LocalStar.Rootless.p3dh_projected_profile_pair
#print axioms LocalStar.Rootless.p3dh_residual_gram
#print axioms LocalStar.Rootless.p3dh_residual_gram_rebase
