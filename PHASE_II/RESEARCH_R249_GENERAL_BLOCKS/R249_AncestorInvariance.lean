import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem r249_ne_ext (b : TreeN) (x : R248Word b) (s : R248Word b) (c : Child (r248Arity b))
    (u : R248Word b) : appL (appL s [c]) (appL u x) ≠ x := by
  intro h
  rw [← appL_assoc] at h
  have he := WordAlg.appL_eq_self h
  cases s with
  | nil => cases he
  | cons y s => cases he

def r249Eta (o : OmegaNode TreeN.zero) (b : TreeN) : R248Word b → R174Vector o
  | [] => omegaHaarCompletion_zero o
  | c::π => omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ (inv (r249P b))) (r249Eta o b π))
      (r249Eval o b π c)

theorem r249_eta_cons (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) (π : R248Word b) :
    r249Eta o b (c::π) = omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ (inv (r249P b))) (r249Eta o b π))
      (r249Eval o b π c) := rfl

theorem r249_eta_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Eta o b π) = r249Eta o b π := by
  induction π with
  | nil => exact omegaHaarCompletion_reminimize_zero o _
  | cons c π ih =>
    rw [r249_eta_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ih,r249_eval_fixed]

theorem r249_not_self_anc (b : TreeN) (w : R248Word b) : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b),
    w = appL (appL s [c]) w := by
  intro h
  obtain ⟨s,c,hs⟩ := h
  have he := WordAlg.appL_eq_self hs.symm
  cases s with
  | nil => cases he
  | cons y s => cases he

theorem r249_eval_block_off (o : OmegaNode TreeN.zero) (b : TreeN) (u w : R248Word b) (c : Child (r248Arity b))
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) (hne : u ≠ w) :
    omegaHaarCompletion_pair o (r249Eval o b u c) (r249Block o b w A) = 𝟘 :=
  r249_block_pair_distinct o b u w _ A (r249_amp_balanced b c) hA hne

theorem r249_eta_pair_off (o : OmegaNode TreeN.zero) (b : TreeN) (π w : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (h : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b), π = appL (appL s [c]) w) :
    omegaHaarCompletion_pair o (r249Eta o b π) (r249Block o b w A) = 𝟘 := by
  induction π with
  | nil => exact omegaHaarCompletion_pair_zero_left o _
  | cons x π ih =>
    have h1 : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b), π = appL (appL s [c]) w := by
      intro hh
      obtain ⟨s,c,hs⟩ := hh
      exact h ⟨x :: s,c,by rw [hs]; rfl⟩
    have h2 : π ≠ w := by
      intro he
      exact h ⟨[],x,by rw [he]; rfl⟩
    rw [r249_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      ih h1,r249_eval_block_off o b π w x A hA h2,mul_zero,add_zero]

theorem r249_coeff_nil (b : TreeN) (A : TreeN → QStar) (c : Child (r248Arity b)) :
    r249Coeff b A c [] = A c.idx := by
  change A c.idx*𝟙 = _
  exact mul_one _

theorem r249_coeff_cons (b : TreeN) (A : TreeN → QStar) (c x : Child (r248Arity b)) (s : R248Word b) :
    r249Coeff b A c (x::s) = inv (r249P b)*r249Coeff b A c s := by
  change A c.idx*(inv (r249P b)*omegaNoteDecay (TreeN.succ b) (Word.depth s)) = _
  exact mul_left_comm _ _ _

theorem r249_eta_pair_anc (o : OmegaNode TreeN.zero) (b : TreeN) (s : R248Word b) (c : Child (r248Arity b))
    (w : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Eta o b (appL (appL s [c]) w)) (r249Block o b w A) =
      TreeR.ofQ (r249Coeff b A c s) := by
  induction s with
  | nil =>
    change omegaHaarCompletion_pair o (r249Eta o b (c::w)) (r249Block o b w A) = _
    rw [r249_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      r249_eta_pair_off o b w w A hA (r249_not_self_anc b w),mul_zero,zero_add,
      omegaHaarCompletion_pair_comm o (r249Eval o b w c) (r249Block o b w A),r249_eval_pair o b w c A hA,r249_coeff_nil]
  | cons x s ih =>
    change omegaHaarCompletion_pair o (r249Eta o b (x::appL (appL s [c]) w)) (r249Block o b w A) = _
    have hne : appL (appL s [c]) w ≠ w := fun he => r249_not_self_anc b w ⟨s,c,he.symm⟩
    rw [r249_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ih,
      r249_eval_block_off o b _ w x A hA hne,add_zero,r249_coeff_cons,TreeR.ofQ_mul]

theorem r249_eta_pair_eval (o : OmegaNode TreeN.zero) (b : TreeN) (s : R248Word b) (c : Child (r248Arity b))
    (w : R248Word b) :
    omegaHaarCompletion_pair o (r249Eta o b (appL (appL s [c]) w)) (r249Eval o b w c) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth s)) := by
  unfold r249Eval
  rw [r249_eta_pair_anc o b s c w _ (r249_amp_balanced b c)]
  unfold r249Coeff
  rw [r249_amp_selected,one_mul]

theorem r249_decay_nonzero (b n : TreeN) : omegaNoteDecay (TreeN.succ b) n ≠ 𝟘 := by
  intro hz
  have hh := r248C_count_decay b n
  rw [hz,mul_zero] at hh
  exact TField.zero_ne_one hh

theorem r249_profile_below_zero (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w u : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Profile o b d h (appL (appL s [c]) w)) (r249Block o b (appL u (appL (appL s [c]) w)) A) = 𝟘 := by
  let π := appL (appL s [c]) w
  have hq := r249_Q_ancestor o b d h s c w (r249Amplitude b c) (r249_amp_balanced b c)
  have hs : r249Coeff b (r249Amplitude b c) c s = omegaNoteDecay (TreeN.succ b) (Word.depth s) := by
    unfold r249Coeff
    rw [r249_amp_selected,one_mul]
  rw [hs] at hq
  apply r246C_real_cancel _ (r249_decay_nonzero b (Word.depth s))
  rw [← omegaHaarCompletion_pair_scale_left,← hq,omegaHaarCompletion_reminimize_selfAdjoint]
  change omegaHaarCompletion_pair o (r249Block o b w (r249Amplitude b c))
    (omegaHaarCompletion_reminimize o (r249Deep o b d π) (r249Block o b (appL u π) A)) = 𝟘
  rw [r249_block_below_fixed o b d h π u A hA]
  apply r249_block_pair_distinct o b w (appL u π) _ A (r249_amp_balanced b c) hA
  intro he
  apply r249_not_self_anc b w
  refine ⟨appL u s,c,?_⟩
  change w = appL (appL (appL u s) [c]) w
  rw [appL_assoc u s [c],appL_assoc u (appL s [c]) w]
  exact he

theorem r249_profile_projection (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 : R248Word b) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Profile o b d h (appL (appL s0 [c0]) w0)) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r248CEnergy b d)) (r249Eta o b (appL (appL s0 [c0]) w0)) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r249_zero_of_block_orth o b
  · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
      omegaHaarCompletion_reminimize_scale,r249_eta_fixed]
  · intro wb A hA
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_reminimize_selfAdjoint,r228_block_fixed o (r249Base o b) wb A]
    change omegaHaarCompletion_pair o (r249Profile o b d h (appL (appL s0 [c0]) w0)) (r249Block o b wb A) +
      -(TreeR.ofQ (r248CEnergy b d)*omegaHaarCompletion_pair o (r249Eta o b (appL (appL s0 [c0]) w0)) (r249Block o b wb A)) = 𝟘
    rcases r249_trichotomy o b (appL (appL s0 [c0]) w0) wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
    · have hna : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b), appL (appL s0 [c0]) w0 = appL (appL s [c]) wb := by
        intro hh
        obtain ⟨s,c,hs⟩ := hh
        rw [hu] at hs
        exact r249_ne_ext b _ s c u hs.symm
      rw [r249_eta_pair_off o b _ wb A hA hna,hu,r249_profile_below_zero o b d h s0 c0 w0 u A hA,mul_zero,neg_zero,add_zero]
    · rw [hs,r249_eta_pair_anc o b s c wb A hA,r249_profile_ancestor_pair o b d h s c wb A hA,
        mul_comm (TreeR.ofQ (r248CEnergy b d)),add_neg_cancel]
    · have hna : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b), appL (appL s0 [c0]) w0 = appL (appL s [c]) wb := by
        intro hh
        obtain ⟨s,c,hs⟩ := hh
        exact hd _ ⟨[],rfl⟩ ((omegaSelectedCone_iff_suffix TreeN.zero o wb _).mpr ⟨appL s [c],hs⟩)
      rw [r249_eta_pair_off o b _ wb A hA hna,mul_zero,neg_zero,add_zero]
      exact r249_profile_disjoint_zero o b d h _ wb A hA hd

theorem r249_ancestor_action (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) w)) (r249Block o b w A) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249Coeff b A c s)*TreeR.ofQ (r248CEnergy b d)) (r249Eta o b (appL (appL s [c]) w)) := by
  have hf : omegaHaarCompletion_reminimize o (r249Base o b) (r249Block o b w A) = r249Block o b w A :=
    r228_block_fixed o (r249Base o b) w A
  unfold omegaHaarAngle
  rw [hf,r249_Q_ancestor o b d h s c w A hA,
    omegaHaarCompletion_reminimize_scale,r249_profile_projection,omegaHaarCompletion_scale_mul]

end LocalStar.Rootless
