import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
local notation "P" => omegaHaarCompletion_reminimize o
local notation "Q" => r249Deep o b d
local notation "Π" => r249Profile o b d h
local notation "H" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
include h in
private theorem p3df_profile_nested_anchor (w t : R248Word b) :
    OmegaHaarAnchorLE (Q (appL t w)) (Q w) := by
  refine ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨r248WordIncl b d h t, ?_⟩⟩
  change omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o w)
    (ArityEmbedding.wordOmega (r248WordIncl b d h t)) = _
  rw [r248C_wordOmega_incl]
  exact (omegaSelectedWordNode_appL TreeN.zero o t w).symm

theorem p3df_profile_project_descendant (w t : R248Word b) (c : Child (r248Arity b)) :
    P (Q (appL t (c::w))) (Π (c::w)) =
      S (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t))) (Π (appL t (c::w))) := by
  have hn := r249_Q_ancestor o b d h [] c w (r249Amplitude b c) (r249_amp_balanced b c)
  change P (Q (c::w)) (r249Eval o b w c) = S (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c [])) (Π (c::w)) at hn
  rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at hn
  have hf := r249_Q_ancestor o b d h t c w (r249Amplitude b c) (r249_amp_balanced b c)
  rw [appL_assoc] at hf
  change P (Q (appL t (c::w))) (r249Eval o b w c) =
    S (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c t)) (Π (appL t (c::w))) at hf
  unfold r249Coeff at hf
  rw [r249_amp_selected,one_mul] at hf
  rw [← hn,omegaHaarCompletion_reminimize_nested_down o _ _ (p3df_profile_nested_anchor o b d h (c::w) t)]
  exact hf

theorem p3df_profile_pair_descendant (w t : R248Word b) (c : Child (r248Arity b)) :
    H (Π (c::w)) (Π (appL t (c::w))) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r248CEnergy b d) := by
  calc
    _ = H (Π (c::w)) (P (Q (appL t (c::w))) (Π (appL t (c::w)))) := by rw [r249_profile_fixed]
    _ = H (P (Q (appL t (c::w))) (Π (c::w))) (Π (appL t (c::w))) :=
      (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
    _ = _ := by
      rw [p3df_profile_project_descendant o b d h w t c,omegaHaarCompletion_pair_scale_left,r249_profile_self]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3df_profile_project_descendant
#print axioms LocalStar.Rootless.p3df_profile_pair_descendant
