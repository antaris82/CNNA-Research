import Phase3_0003.LimitGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3d_eval_projection (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) :
    omegaHaarCompletion_reminimize o (r249Deep o b d (appL (appL s [c]) w)) (r249Eval o b w c) =
      omegaHaarCompletion_scale o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth s)))
        (r249Profile o b d h (appL (appL s [c]) w)) := by
  unfold r249Eval
  rw [r249_Q_ancestor o b d h s c w _ (r249_amp_balanced b c)]
  unfold r249Coeff
  rw [r249_amp_selected,one_mul]

theorem p3d_eta_projection_gen (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) :
    ∀ (π ρ : R248Word b),
      omegaHaarCompletion_reminimize o (r249Deep o b d (appL ρ π)) (r249Eta o b π) =
        omegaHaarCompletion_scale o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*r249NormSq b (Word.depth π)))
          (r249Profile o b d h (appL ρ π)) := by
  intro π
  induction π with
  | nil =>
    intro ρ
    change omegaHaarCompletion_reminimize o _ (omegaHaarCompletion_zero o) = omegaHaarCompletion_scale o
      (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*𝟘)) _
    rw [omegaHaarCompletion_reminimize_zero,mul_zero,TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]
  | cons x π ih =>
    intro ρ
    have hassoc : appL ρ (x::π) = appL (appL ρ [x]) π := by rw [appL_assoc]; rfl
    rw [hassoc,r249_eta_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      ih (appL ρ [x]),p3d_eval_projection o b d h ρ x π,omegaHaarCompletion_scale_mul,← omegaHaarCompletion_scale_add_scalar]
    apply congrArg (fun r => omegaHaarCompletion_scale o r (r249Profile o b d h (appL (appL ρ [x]) π)))
    rw [r249_depth_last]
    change TreeR.ofQ (inv (r249P b))*TreeR.ofQ ((inv (r249P b)*omegaNoteDecay (TreeN.succ b) (Word.depth ρ))*r249NormSq b (Word.depth π)) +
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth ρ)) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*((inv (r249P b)*inv (r249P b))*r249NormSq b (Word.depth π)+𝟙))
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    rw [left_distrib,mul_one]
    have he : inv (r249P b)*((inv (r249P b)*omegaNoteDecay (TreeN.succ b) (Word.depth ρ))*r249NormSq b (Word.depth π)) =
      omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*((inv (r249P b)*inv (r249P b))*r249NormSq b (Word.depth π)) := by
      let a := inv (r249P b)
      let z := omegaNoteDecay (TreeN.succ b) (Word.depth ρ)
      let N := r249NormSq b (Word.depth π)
      change a*((a*z)*N) = z*((a*a)*N)
      rw [← mul_assoc a (a*z) N,← mul_assoc a a z,mul_comm (a*a) z,mul_assoc z (a*a) N]
    rw [he]

theorem p3d_actual_projection_profile (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) :
    p3bPathProjection o b d π = omegaHaarCompletion_scale o (TreeR.ofQ (r249NormSq b (Word.depth π))) (r249Profile o b d h π) := by
  have he := p3d_eta_projection_gen o b d h π []
  change p3bPathProjection o b d π = omegaHaarCompletion_scale o (TreeR.ofQ (𝟙*r249NormSq b (Word.depth π))) (r249Profile o b d h π) at he
  rw [one_mul] at he
  exact he

theorem p3d_projection_pinned_profile (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π : R248Word b) (v : OmegaNode TreeN.zero) :
    let t := omegaSelectedWordNode TreeN.zero o π
    let S := r248Stage t b d h (r248C_formTail b d h)
    (omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d π)).potential v =
      TreeR.ofQ (r249NormSq b (Word.depth π)) *
        (omegaHaarStagePotential t d S v + -omegaHaarStagePotential t d S o) := by
  dsimp only
  rw [p3d_actual_projection_profile o b d h π,omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential]
  unfold r249Profile r248Profile
  rw [omegaHaarCompletion_includeUnion_pinned] <;> rfl

theorem p3d_projection_selected_potential (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π : R248Word b) (w : R248Word d)
    (ho : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) o) :
    (omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d π)).potential
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) w) =
      TreeR.ofQ (r249NormSq b (Word.depth π)) * (TreeR.ofQ (r248Input b (ArityEmbedding.wordOmega w) +
        r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w)) + -TreeR.ofQ (r248Constant b d)) := by
  rw [p3d_projection_pinned_profile o b d h π]
  have hf := r248C_liftFormula (omegaSelectedWordNode TreeN.zero o π) b d h
  rw [hf.1 w,hf.2 o ho]

theorem p3d_projection_exterior_zero (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π : R248Word b) (v : OmegaNode TreeN.zero)
    (ho : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) o)
    (hv : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v) :
    (omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d π)).potential v = 𝟘 := by
  rw [p3d_projection_pinned_profile o b d h π]
  have hf := r248C_liftFormula (omegaSelectedWordNode TreeN.zero o π) b d h
  rw [hf.2 v hv,hf.2 o ho,add_neg_cancel,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3d_eval_projection
#print axioms LocalStar.Rootless.p3d_eta_projection_gen
#print axioms LocalStar.Rootless.p3d_actual_projection_profile
#print axioms LocalStar.Rootless.p3d_projection_pinned_profile
#print axioms LocalStar.Rootless.p3d_projection_selected_potential
#print axioms LocalStar.Rootless.p3d_projection_exterior_zero
