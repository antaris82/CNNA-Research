import Phase3_0003.LimitGeometry
import Phase3_0002.Lie

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev p3dStage (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :=
  p3bPathProjection o b (b+n) π

abbrev p3dProjector (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :=
  omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π)

theorem p3d_limit_not_in_image (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    ¬ ∃ X : OmegaHaarNamedEnergyCompletion o, p3dProjector o b (x::ρ) n X = p3cArityLimit o b (x::ρ) := by
  intro h
  obtain ⟨X,hX⟩ := h
  apply p3c_arity_limit_not_fixed o b x ρ n
  rw [← hX]
  exact omegaHaarCompletion_reminimize_idem o _ X

theorem p3d_stage_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLE m n) : p3dProjector o b π n (p3dStage o b π m) = p3dStage o b π m :=
  omegaHaarCompletion_reminimize_nested_up o _ _
    (p3_same_path_anchor_nested o b (b+m) (b+n) π (TreeN.add_le_add_left b h)) _

theorem p3d_stage_lower (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLE n m) : p3dProjector o b π n (p3dStage o b π m) = p3dStage o b π n :=
  omegaHaarCompletion_reminimize_nested_down o _ _
    (p3_same_path_anchor_nested o b (b+n) (b+m) π (TreeN.add_le_add_left b h)) _

theorem p3d_increment_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLT m n) : p3dProjector o b π n (p3bPathIncrement o b π m) = p3bPathIncrement o b π m := by
  change omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π)
    (omegaHaarCompletion_difference o (p3dStage o b π (TreeN.succ m)) (p3dStage o b π m)) = _
  rw [omegaHaarCompletion_reminimize_difference]
  change omegaHaarCompletion_difference o (p3dProjector o b π n (p3dStage o b π (TreeN.succ m)))
    (p3dProjector o b π n (p3dStage o b π m)) = _
  rw [p3d_stage_fixed o b π n _ (TreeN.succ_le_of_lt h), p3d_stage_fixed o b π n m (TreeN.le_of_lt h)] <;> rfl

theorem p3d_increment_killed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLE n m) : p3dProjector o b π n (p3bPathIncrement o b π m) = omegaHaarCompletion_zero o := by
  change omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π)
    (omegaHaarCompletion_difference o (p3dStage o b π (TreeN.succ m)) (p3dStage o b π m)) = _
  rw [omegaHaarCompletion_reminimize_difference]
  change omegaHaarCompletion_difference o (p3dProjector o b π n (p3dStage o b π (TreeN.succ m)))
    (p3dProjector o b π n (p3dStage o b π m)) = _
  rw [p3d_stage_lower o b π n _ (TreeN.le_trans h (TreeN.le_succ m)),p3d_stage_lower o b π n m h]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem p3d_limit_tail_killed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLE n m) : p3dProjector o b π n
      (omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π m)) = omegaHaarCompletion_zero o := by
  unfold p3dProjector
  rw [omegaHaarCompletion_reminimize_difference,p3c_arity_limit_projection]
  change omegaHaarCompletion_difference o (p3dStage o b π n) (p3dProjector o b π n (p3dStage o b π m)) = _
  rw [p3d_stage_lower o b π n m h]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem p3d_ancestor_residual_killed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    p3dProjector o b π n (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)) = omegaHaarCompletion_zero o := by
  unfold p3dProjector
  rw [omegaHaarCompletion_reminimize_difference,p3c_arity_limit_projection]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem p3d_ancestor_residual_pair_increment (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (m : TreeN) :
    omegaHaarCompletion_pair o (p3bPathIncrement o b π m)
      (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)) = 𝟘 := by
  let n := TreeN.succ m
  have hf := p3d_increment_fixed o b π n m (TreeN.lt_succ_self m)
  calc
    _ = omegaHaarCompletion_pair o (p3dProjector o b π n (p3bPathIncrement o b π m))
      (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)) := by rw [hf]
    _ = _ := by
      change omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π) (p3bPathIncrement o b π m)) _ = _
      rw [omegaHaarCompletion_reminimize_selfAdjoint]
      change omegaHaarCompletion_pair o (p3bPathIncrement o b π m) (p3dProjector o b π n _) = _
      rw [p3d_ancestor_residual_killed,omegaHaarCompletion_pair_zero_right]

def p3dPartialSum (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) : TreeN → OmegaHaarNamedEnergyCompletion o
  | [] => omegaHaarCompletion_zero o
  | _::n => omegaHaarCompletion_add o (p3dPartialSum o b π n) (p3bPathIncrement o b π n)

theorem p3d_partial_sum_stage (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    p3dPartialSum o b π n = p3dStage o b π n := by
  induction n with
  | nil =>
    change omegaHaarCompletion_zero o = p3bPathProjection o b (b+TreeN.zero) π
    rw [TreeN.add_zero,p3c_equal_arity_zero]
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_add o (p3dPartialSum o b π n)
      (omegaHaarCompletion_difference o (p3dStage o b π (TreeN.succ n)) (p3dStage o b π n)) = _
    rw [ih]
    apply omegaHaarCompletion_pair_ext o
    intro X
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
    rw [add_left_comm,add_neg_cancel,add_zero]
    rfl

theorem p3d_partial_sum_converges (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    OmegaHaarCompletionConverges o (p3dPartialSum o b π) (p3cArityLimit o b π) := by
  rw [show p3dPartialSum o b π = fun n => p3dStage o b π n from funext (p3d_partial_sum_stage o b π)]
  exact p3c_arity_limit_converges o b π

theorem p3d_partial_sum_exact_tail (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    r73HaarSqDist o (p3cArityLimit o b π) (p3dPartialSum o b π n) = TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n)) := by
  rw [p3d_partial_sum_stage]
  exact p3c_arity_limit_exact_tail o b π n

theorem p3d_increment_bracket (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (i j k : TreeN)
    (hij : TreeN.PathLT i j) (hik : TreeN.PathLT i k) (X : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarOperatorBracket o (r187OuterSkew o (p3bPathIncrement o b π j) (p3bPathIncrement o b π i))
      (r187OuterSkew o (p3bPathIncrement o b π k) (p3bPathIncrement o b π i)) X =
      omegaHaarCompletion_scale o (omegaHaarCompletion_pair o (p3bPathIncrement o b π i) (p3bPathIncrement o b π i))
        (r187OuterSkew o (p3bPathIncrement o b π k) (p3bPathIncrement o b π j) X) :=
  p3b_outer_bracket_common o _ _ _ X (p3b_path_increment_pair_zero o b π i j hij) (p3b_path_increment_pair_zero o b π i k hik)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dStage
#print axioms LocalStar.Rootless.p3dProjector
#print axioms LocalStar.Rootless.p3d_limit_not_in_image
#print axioms LocalStar.Rootless.p3d_stage_fixed
#print axioms LocalStar.Rootless.p3d_stage_lower
#print axioms LocalStar.Rootless.p3d_increment_fixed
#print axioms LocalStar.Rootless.p3d_increment_killed
#print axioms LocalStar.Rootless.p3d_limit_tail_killed
#print axioms LocalStar.Rootless.p3d_ancestor_residual_killed
#print axioms LocalStar.Rootless.p3d_ancestor_residual_pair_increment
#print axioms LocalStar.Rootless.p3dPartialSum
#print axioms LocalStar.Rootless.p3d_partial_sum_stage
#print axioms LocalStar.Rootless.p3d_partial_sum_converges
#print axioms LocalStar.Rootless.p3d_partial_sum_exact_tail
#print axioms LocalStar.Rootless.p3d_increment_bracket
