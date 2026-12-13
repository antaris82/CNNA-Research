import Phase3_0120.BranchAccess
import Phase3_0107.ShellWord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "R" => omegaHaarCompletion_reflection g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g
local notation "W" => p3dkPrimitiveWordExpr
local notation "A" => omegaHaarCompletion_add g

theorem p3dr_layer_head_commute (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ b, InL b w → p3accBoundaryAlphabet a b) (x : H) :
    R a (ev (W w) x) = ev (W w) (R a x) := by
  have hc (b : OmegaHaarAnchorIndex) (hb : p3accBoundaryAlphabet a b) (y : H) :
      ev (r186ReflectionExpr a) (P b y) = P b (ev (r186ReflectionExpr a) y) := by
    have hb' : p3accBoundaryAlphabet b a := fun h => hb (h.elim (fun h1 => Or.inr h1) (fun h2 => Or.inl h2))
    simpa only [r186ReflectionExpr_eval] using ((p3acc_boundary_reflection_commute_iff g b a).mpr hb' y).symm
  have he := r185RegionExpr_commute g (p3accBoundaryAlphabet a) (ev (r186ReflectionExpr a))
    (r181ResponseEval_add g _) (r181ResponseEval_scale g _) hc (W w) (p3dk_primitive_word_local _ w hw) x
  simpa only [r186ReflectionExpr_eval] using he

theorem p3dr_commuting_layer_involution (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a b, InL a w → InL b w → p3accBoundaryAlphabet a b) (x : H) :
    ev (W w) (ev (W w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have ht : ∀ b, InL b w → p3accBoundaryAlphabet a b := fun b hb => hw a b (Or.inl rfl) (Or.inr hb)
    change ev (r186ReflectionExpr a) (ev (W w) (ev (r186ReflectionExpr a) (ev (W w) x))) = x
    simp only [r186ReflectionExpr_eval]
    rw [← p3dr_layer_head_commute g a w ht,
      ih (fun b c hb hc => hw b c (Or.inr hb) (Or.inr hc)),omegaHaarCompletion_reflection_involution]

theorem p3dr_two_layer_inverse (v w : List OmegaHaarAnchorIndex)
    (hv : ∀ a b, InL a v → InL b v → p3accBoundaryAlphabet a b)
    (hw : ∀ a b, InL a w → InL b w → p3accBoundaryAlphabet a b) (x : H) :
    ev (W v) (ev (W w) (ev (W w) (ev (W v) x))) = x := by
  rw [p3dr_commuting_layer_involution g w hw,p3dr_commuting_layer_involution g v hv]

theorem p3dr_disjoint_sum_idem (a b : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint a b) (x : H) :
    A (P a (A (P a x) (P b x))) (P b (A (P a x) (P b x))) = A (P a x) (P b x) := by
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_disjoint_zero g a b x h,
    omegaHaarCompletion_reminimize_disjoint_zero g b a x (fun e => (h e).symm),
    omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem p3dr_disjoint_layer_read (a b : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint a b) (x y : H) :
    B y (R a (R b x)) = B y x + -(omegaRealTwo * B y (A (P a x) (P b x))) := by
  change B y (omegaHaarCompletion_responseStep g a b x) = _
  rw [omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_reminimize_disjoint_zero g a b x h,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
    omegaHaarCompletion_pair_add_right,left_distrib,neg_add]
  exact (add_assoc _ _ _).symm.trans (add_comm _ _)

theorem p3dr_aggregate_compression (p a b : OmegaHaarAnchorIndex) (x : H) (l m : TreeR QStar)
    (ha : P p (P a x) = S l x) (hb : P p (P b x) = S m x) :
    P p (A (P a x) (P b x)) = S (l+m) x := by
  rw [omegaHaarCompletion_reminimize_add,ha,hb,omegaHaarCompletion_scale_add_scalar]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dr_layer_head_commute
#print axioms LocalStar.Rootless.p3dr_commuting_layer_involution
#print axioms LocalStar.Rootless.p3dr_two_layer_inverse
#print axioms LocalStar.Rootless.p3dr_disjoint_sum_idem
#print axioms LocalStar.Rootless.p3dr_disjoint_layer_read
#print axioms LocalStar.Rootless.p3dr_aggregate_compression
