import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileBridge
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r249Deep (o : OmegaNode TreeN.zero) (b d : TreeN) (π : R248Word b) : OmegaHaarAnchorIndex :=
  ⟨omegaSelectedWordNode TreeN.zero o π,d⟩

abbrev r249Profile (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) : R174Vector o :=
  r248Profile o (omegaSelectedWordNode TreeN.zero o π) b d h (r248C_formTail b d h)

def r249Coeff (b : TreeN) (A : TreeN → QStar) (c : Child (r248Arity b)) (s : R248Word b) : QStar :=
  A c.idx*omegaNoteDecay (TreeN.succ b) (Word.depth s)

theorem r249_depth_last (b : TreeN) (s : R248Word b) (c : Child (r248Arity b)) :
    Word.depth (appL s [c]) = TreeN.succ (Word.depth s) := by
  rw [WordAlg.depth_appL,show Word.depth ([c] : R248Word b) = TreeN.one from rfl,
    TreeN.add_comm (Word.depth s) TreeN.one]
  rfl

theorem r249_coeff_normalized (b : TreeN) (A : TreeN → QStar) (c : Child (r248Arity b)) (s : R248Word b) :
    r248Coeff b A c s*natCast (r248Arity b) = r249Coeff b A c s := by
  unfold r248Coeff r249Coeff
  rw [r249_depth_last]
  change (A c.idx*(inv (r249P b)*omegaNoteDecay (TreeN.succ b) (Word.depth s)))*r249P b = _
  rw [mul_assoc (A c.idx),mul_right_comm (inv (r249P b)) (omegaNoteDecay (TreeN.succ b) (Word.depth s)) (r249P b),
    (inv_mul_cancel' (omegaNoteArity_ne_zero (TreeN.succ b)) : inv (r249P b)*r249P b = 𝟙),one_mul]

theorem r249_ancestor_rebase (o t : OmegaNode TreeN.zero) (b : TreeN) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    r248Ancestor o t b A = r228Block o ⟨t,b⟩ [] A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  apply omegaPinnedReal_ext
  intro v
  unfold r248Ancestor
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_potential,r248_root_pinned b t v A hA,r248_root_pinned b t o A hA]
  refine Eq.trans ?_ (r228_finite_pinned_at o ⟨t,b⟩ (r228BlockPot b [] A) (omegaHaarWordPot_balanced _) v).symm
  dsimp only
  unfold r228BlockPot
  rw [r228_blockLift b t [] A hA]
  rfl

theorem r249_Q_ancestor (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_reminimize o (r249Deep o b d (appL (appL s [c]) w)) (r249Block o b w A) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249Coeff b A c s)) (r249Profile o b d h (appL (appL s [c]) w)) := by
  have hb : r249Block o b w A = r248Ancestor o (omegaSelectedWordNode TreeN.zero o w) b A :=
    (r228_block_reanchor o (r249Base o b) w A hA).trans (r249_ancestor_rebase o _ b A hA).symm
  rw [hb]
  have hp := r248C_project_ancestor o (omegaSelectedWordNode TreeN.zero o w) b d h A hA c s
  rw [r249_coeff_normalized] at hp
  have hn := omegaSelectedWordNode_appL TreeN.zero o (appL s [c]) w
  rw [← hn] at hp
  exact hp

theorem r249_profile_fixed (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) :
    omegaHaarCompletion_reminimize o (r249Deep o b d π) (r249Profile o b d h π) = r249Profile o b d h π :=
  omegaHaarCompletion_reminimize_fixesStage o (r249Deep o b d π) _

theorem r249_profile_self (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) :
    omegaHaarCompletion_pair o (r249Profile o b d h π) (r249Profile o b d h π) = TreeR.ofQ (r248CEnergy b d) := by
  rw [omegaHaarCompletion_pair_self]
  exact r248C_profile_energy o _ b d h

theorem r249_profile_ancestor_pair (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Profile o b d h (appL (appL s [c]) w)) (r249Block o b w A) =
      TreeR.ofQ (r249Coeff b A c s)*TreeR.ofQ (r248CEnergy b d) := by
  rw [← r249_profile_fixed o b d h (appL (appL s [c]) w),omegaHaarCompletion_reminimize_selfAdjoint,
    r249_Q_ancestor o b d h s c w A hA,omegaHaarCompletion_pair_scale_right,r249_profile_self]

theorem r249_ancestor_matrix_entry (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s t : R248Word b) (c f : Child (r248Arity b)) (u v : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun j => B j.idx) = 𝟘)
    (he : appL (appL s [c]) u = appL (appL t [f]) v) :
    omegaHaarCompletion_pair o (r249Block o b u A)
      (omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) u)) (r249Block o b v B)) =
      TreeR.ofQ (r249Coeff b A c s)*(TreeR.ofQ (r249Coeff b B f t)*TreeR.ofQ (r248CEnergy b d)) := by
  have h1 := r249_Q_ancestor o b d h s c u A hA
  have h2 : omegaHaarCompletion_reminimize o (r249Deep o b d (appL (appL s [c]) u)) (r249Block o b v B) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249Coeff b B f t)) (r249Profile o b d h (appL (appL s [c]) u)) := by
    rw [he]
    exact r249_Q_ancestor o b d h t f v B hB
  rw [r246_compression_pair o (r249Base o b) _ _ _ (r228_block_fixed o (r249Base o b) u A)
    (r228_block_fixed o (r249Base o b) v B),h1,h2,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,r249_profile_self]

theorem r249_block_below_fixed (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π u : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_reminimize o (r249Deep o b d π) (r249Block o b (appL u π) A) = r249Block o b (appL u π) A := by
  apply r228_block_fixed_in_ancestor o (r249Base o b) _ (appL u π) A hA
  refine ⟨h,(omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨r248WordIncl b d h u,?_⟩⟩
  change omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (ArityEmbedding.wordOmega (r248WordIncl b d h u)) = _
  rw [r248C_wordOmega_incl]
  exact (omegaSelectedWordNode_appL TreeN.zero o u π).symm

theorem r249_block_disjoint_zero (o : OmegaNode TreeN.zero) (b d : TreeN) (π w : R248Word b)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hd : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o w) v) :
    omegaHaarCompletion_reminimize o (r249Deep o b d π) (r249Block o b w A) = omegaHaarCompletion_zero o := by
  have hf : omegaHaarCompletion_reminimize o (r249Deep o b b w) (r249Block o b w A) = r249Block o b w A :=
    r228_block_fixed_in_ancestor o (r249Base o b) _ w A hA (omegaHaarAnchorLE_refl _)
  have hz := omegaHaarCompletion_reminimize_disjoint_zero o (r249Deep o b d π) (r249Deep o b b w) (r249Block o b w A) (by
    intro e
    letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o w) e.1
    by_cases he : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o w) e.1
    · left
      intro n hn
      exact hd e.1 (r227_cut_parent_in_cone _ _ _ e hn) he
    · right
      intro n hn
      exact he (r227_cut_parent_in_cone _ _ _ e hn))
  rw [hf] at hz
  exact hz

theorem r249_profile_disjoint_zero (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π w : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hd : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o w) v) :
    omegaHaarCompletion_pair o (r249Profile o b d h π) (r249Block o b w A) = 𝟘 := by
  rw [← r249_profile_fixed o b d h π,omegaHaarCompletion_reminimize_selfAdjoint,
    r249_block_disjoint_zero o b d π w A hA hd,omegaHaarCompletion_pair_zero_right]

end LocalStar.Rootless
