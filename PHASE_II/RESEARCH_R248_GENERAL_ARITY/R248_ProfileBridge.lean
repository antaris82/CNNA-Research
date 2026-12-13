import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def r248Input (b : TreeN) (w : Word TreeN) : QStar :=
  inv (natCast (r248Arity b))*(𝟙 + -omegaNoteDecay (TreeN.succ b) (r248Scan b w))

def R248LiftFormula (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) : Prop :=
  (∀ w : R248Word d,
    omegaHaarStagePotential root d (r248Stage root b d h ht) (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r248Input b (ArityEmbedding.wordOmega w)+
        r248Constant b d*omegaNoteDecay (TreeN.succ d) (Word.depth w))) ∧
  (∀ v : OmegaNode TreeN.zero, ¬ OmegaInCone TreeN.zero root v →
    omegaHaarStagePotential root d (r248Stage root b d h ht) v = TreeR.ofQ (r248Constant b d))

theorem r248_stage_of_input (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) (hf : R248LiftFormula root b d h ht) (X : R174Vector o)
    (hc : 𝟘 ≤ r248Constant b d) (hc1 : r248Constant b d ≤ 𝟙)
    (hX : ∀ w : R248Word d, r241SectorInput o ⟨root,d⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r248Input b (ArityEmbedding.wordOmega w))) :
    omegaHaarCompletion_sectorStage o ⟨root,d⟩ X = r248Stage root b d h ht := by
  apply r241_sectorStage_of_geometric
  intro w
  dsimp only
  rw [hX w,hf.1 w]
  exact r242_geometric_residual_sq _ _ _ hc hc1 (omegaNoteDecay_nonneg _ _)

theorem r248_projection_scaled (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) (hf : R248LiftFormula root b d h ht) (X : R174Vector o) (c : QStar)
    (hc : 𝟘 ≤ r248Constant b d) (hc1 : r248Constant b d ≤ 𝟙) (hcne : c ≠ 𝟘)
    (hX : ∀ w : R248Word d, r241SectorInput o ⟨root,d⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (c*r248Input b (ArityEmbedding.wordOmega w))) (v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o ⟨root,d⟩ X)).potential v =
      TreeR.ofQ c*(omegaHaarStagePotential root d (r248Stage root b d h ht) v +
        -omegaHaarStagePotential root d (r248Stage root b d h ht) o) := by
  let Y := omegaHaarCompletion_scale o (TreeR.ofQ (inv c)) X
  have hY : ∀ w : R248Word d, r241SectorInput o ⟨root,d⟩ Y (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (r248Input b (ArityEmbedding.wordOmega w)) := by
    intro w
    change r241SectorInput o ⟨root,d⟩ (omegaHaarCompletion_scale o (TreeR.ofQ (inv c)) X) _ = _
    rw [r242_input_scale,hX w,← TreeR.ofQ_mul,← mul_assoc,inv_mul_cancel' hcne,one_mul]
  have hs := r248_stage_of_input o root b d h ht hf Y hc hc1 hY
  have hpin := r241_sector_pinned_of_stage o ⟨root,d⟩ Y (r248Stage root b d h ht) hs v
  have hrec : omegaHaarCompletion_scale o (TreeR.ofQ c) Y = X := by
    change omegaHaarCompletion_scale o (TreeR.ofQ c) (omegaHaarCompletion_scale o (TreeR.ofQ (inv c)) X) = X
    rw [omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul,mul_inv_cancel' hcne,TreeR.ofQ_one,omegaHaarCompletion_scale_one]
  have he := congrArg (omegaHaarCompletion_reminimize o ⟨root,d⟩) hrec
  rw [omegaHaarCompletion_reminimize_scale] at he
  rw [← he,omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential,hpin]

theorem r248_projection_of_zero_input (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector o)
    (hX : ∀ w : R248Word a.b, r241SectorInput o a X (omegaSelectedWordNode TreeN.zero a.root w) = 𝟘) :
    omegaHaarCompletion_reminimize o a X = omegaHaarCompletion_zero o := by
  have h := r242_reminimize_of_offset_square o a X (omegaHaarCompletion_zero o) 𝟘 (by
    intro w
    dsimp only
    rw [hX w,r246_sectorInput_zero,TreeR.ofQ_zero,zero_add,add_zero,neg_zero,zero_mul]
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.mul_nonneg (omegaNoteDecay_nonneg _ _) (omegaNoteDecay_nonneg _ _)))
  rw [omegaHaarCompletion_reminimize_zero] at h
  exact h

def r248Profile (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) : R174Vector o :=
  omegaHaarCompletion_includeUnion o (omegaHaarGlobalUnion_include ⟨root,d⟩ (r248Stage root b d h ht))

theorem r248_project_common (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) (hf : R248LiftFormula root b d h ht) (X : R174Vector o) (c : QStar)
    (hc : 𝟘 ≤ r248Constant b d) (hc1 : r248Constant b d ≤ 𝟙)
    (hX : ∀ w : R248Word d, r241SectorInput o ⟨root,d⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (c*r248Input b (ArityEmbedding.wordOmega w))) :
    omegaHaarCompletion_reminimize o ⟨root,d⟩ X = omegaHaarCompletion_scale o (TreeR.ofQ c) (r248Profile o root b d h ht) := by
  cases decEqK c 𝟘 with
  | isTrue hz =>
    subst c
    rw [TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]
    apply r248_projection_of_zero_input
    intro w
    rw [hX w,zero_mul,TreeR.ofQ_zero]
  | isFalse hz =>
    apply omegaHaarNamedEnergyCompletion_pinned_injective o
    apply omegaPinnedReal_ext
    intro v
    refine (r248_projection_scaled o root b d h ht hf X c hc hc1 hz hX v).trans ?_
    rw [omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential]
    unfold r248Profile
    rw [omegaHaarCompletion_includeUnion_pinned] <;> rfl

theorem r248_project_ancestor_of_lift (o t : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
    (c : Child (r248Arity b)) (s : R248Word b)
    (hf : R248LiftFormula (omegaSelectedWordNode TreeN.zero t (appL s [c])) b d h ht)
    (hc : 𝟘 ≤ r248Constant b d) (hc1 : r248Constant b d ≤ 𝟙) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero t (appL s [c]),d⟩ (r248Ancestor o t b A) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r248Coeff b A c s*natCast (r248Arity b)))
        (r248Profile o (omegaSelectedWordNode TreeN.zero t (appL s [c])) b d h ht) := by
  apply r248_project_common o _ b d h ht hf _ _ hc hc1
  intro w
  refine (r248_ancestor_input o t b d A hA c s (ArityEmbedding.wordOmega w)).trans ?_
  unfold r248Input
  have hp : (natCast (r248Arity b) : QStar) ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  rw [← mul_assoc, mul_assoc (r248Coeff b A c s),LocalStar.mul_inv_self hp,mul_one]

end LocalStar.Rootless
