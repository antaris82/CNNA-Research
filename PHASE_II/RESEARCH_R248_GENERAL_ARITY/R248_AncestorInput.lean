import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev R248Word (b : TreeN) := Word (Child (TreeN.succ (TreeN.succ b)))

def r248Scan (b : TreeN) (w : Word TreeN) : TreeN :=
  (omegaSectorScan (TreeN.succ (TreeN.succ b)) w).2

theorem r248_decay_add (b i j : TreeN) :
    omegaNoteDecay b (i+j) = omegaNoteDecay b i * omegaNoteDecay b j := by
  induction i with
  | nil =>
    change omegaNoteDecay b j = 𝟙 * omegaNoteDecay b j
    rw [one_mul]
  | cons u i ih =>
    cases u
    change inv (omegaNoteArity b)*omegaNoteDecay b (i+j) =
      (inv (omegaNoteArity b)*omegaNoteDecay b i)*omegaNoteDecay b j
    rw [ih,mul_assoc]

theorem r248_scan_append (b : TreeN) (w : Word TreeN) (s : R248Word b) :
    omegaSectorScan (TreeN.succ (TreeN.succ b)) (appL w (ArityEmbedding.wordOmega s)) =
      ((omegaSectorScan (TreeN.succ (TreeN.succ b)) w).1, Word.depth s + r248Scan b w) := by
  induction w with
  | nil =>
    change omegaSectorScan (TreeN.succ (TreeN.succ b)) (ArityEmbedding.wordOmega s) = (true,Word.depth s + TreeN.zero)
    rw [omegaSectorScan_selected,TreeN.add_zero]
  | cons c w ih =>
    change (if (omegaSectorScan (TreeN.succ (TreeN.succ b)) (appL w (ArityEmbedding.wordOmega s))).1 = true ∧
      TreeN.PathLT c (TreeN.succ (TreeN.succ b)) then
      (true,TreeN.succ (omegaSectorScan (TreeN.succ (TreeN.succ b)) (appL w (ArityEmbedding.wordOmega s))).2)
      else (false,(omegaSectorScan (TreeN.succ (TreeN.succ b)) (appL w (ArityEmbedding.wordOmega s))).2)) = _
    rw [ih]
    by_cases h : (omegaSectorScan (TreeN.succ (TreeN.succ b)) w).1 = true ∧ TreeN.PathLT c (TreeN.succ (TreeN.succ b))
    · rw [ite_eq_left h]
      have hs : omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w) = (true,TreeN.succ (r248Scan b w)) := by
        change (if (omegaSectorScan (TreeN.succ (TreeN.succ b)) w).1 = true ∧ TreeN.PathLT c (TreeN.succ (TreeN.succ b)) then
          (true,TreeN.succ (r248Scan b w)) else (false,r248Scan b w)) = _
        rw [ite_eq_left h]
      change _ = ((omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w)).1,
        Word.depth s + (omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w)).2)
      rw [hs,TreeN.add_succ]
    · rw [ite_eq_right h]
      have hs : omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w) = (false,r248Scan b w) := by
        change (if (omegaSectorScan (TreeN.succ (TreeN.succ b)) w).1 = true ∧ TreeN.PathLT c (TreeN.succ (TreeN.succ b)) then
          (true,TreeN.succ (r248Scan b w)) else (false,r248Scan b w)) = _
        rw [ite_eq_right h]
      change _ = ((omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w)).1,
        Word.depth s + (omegaSectorScan (TreeN.succ (TreeN.succ b)) (c::w)).2)
      rw [hs]

theorem r248_wordOmega_append (b : TreeN) (u v : R248Word b) :
    ArityEmbedding.wordOmega (appL u v) = appL (ArityEmbedding.wordOmega u) (ArityEmbedding.wordOmega v) := by
  unfold ArityEmbedding.wordOmega ArityEmbedding.mapWord
  exact mapL_appL _ _ _

theorem r248_first_path (b : TreeN) (w : Word TreeN) (c : Child (TreeN.succ (TreeN.succ b))) (s : R248Word b) :
    omegaSectorFirst (appL w (ArityEmbedding.wordOmega (appL s [c]))) = c.idx := by
  rw [r248_wordOmega_append b]
  change omegaSectorFirst (appL w (appL (ArityEmbedding.wordOmega s) [c.idx])) = _
  rw [← appL_assoc]
  exact r246_first_suffix _ _

def r248Mode (b : TreeN) (t : OmegaNode TreeN.zero) (A : TreeN → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaShiftedHaarMode (TreeN.succ b) t (omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx))

def r248Ancestor (o t : OmegaNode TreeN.zero) (b : TreeN) (A : TreeN → QStar) : R174Vector o :=
  omegaHaarCompletion_rebase t o (r228Block t ⟨t,b⟩ [] A)

def r248Coeff (b : TreeN) (A : TreeN → QStar) (c : Child (TreeN.succ (TreeN.succ b))) (s : R248Word b) : QStar :=
  A c.idx * omegaNoteDecay (TreeN.succ b) (Word.depth (appL s [c]))

theorem r248_root_pinned (b : TreeN) (t v : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c.idx) = 𝟘) :
    (omegaHaarNamedEnergyCompletion_pinned t (r228Block t ⟨t,b⟩ [] A)).potential v = TreeR.ofQ (r248Mode b t A v) := by
  unfold r228Block
  refine (r228_finite_pinned_at t ⟨t,b⟩ _ _ v).trans ?_
  change TreeR.ofQ (omegaHaarFiniteLift b t (r228BlockPot b [] A) v) +
    -TreeR.ofQ (omegaHaarFiniteLift b t (r228BlockPot b [] A) t) = _
  unfold r228BlockPot
  rw [r228_blockLift b t [] A hA]
  change TreeR.ofQ (r248Mode b t A v) + -TreeR.ofQ (r248Mode b t A t) = _
  have hz : r248Mode b t A t = 𝟘 := omegaShiftedHaarMode_root _ _ _
  rw [hz,TreeR.ofQ_zero,neg_zero,add_zero]

theorem r248_mode_path (b : TreeN) (t : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (c : Child (TreeN.succ (TreeN.succ b))) (s : R248Word b) (w : Word TreeN) :
    r248Mode b t A (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w) =
      A c.idx * (𝟙 + -omegaNoteDecay (TreeN.succ b) (Word.depth (appL s [c]) + r248Scan b w)) := by
  have he : omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w =
      omegaDescend TreeN.zero t (appL w (ArityEmbedding.wordOmega (appL s [c]))) :=
    (omegaDescend_appL_words TreeN.zero t w (ArityEmbedding.wordOmega (appL s [c]))).symm
  unfold r248Mode
  rw [he,omegaShiftedHaarMode_descend,r248_scan_append b,r248_first_path b]
  have ha := congrFun (omegaFiniteSectorAmplitudeTable_extend b (fun c => A c.idx)) c
  change omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx) c.idx = A c.idx at ha
  rw [ha] <;> rfl

theorem r248_ancestor_input (o t : OmegaNode TreeN.zero) (b d : TreeN) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c.idx) = 𝟘)
    (c : Child (TreeN.succ (TreeN.succ b))) (s : R248Word b) (w : Word TreeN) :
    r241SectorInput o ⟨omegaSelectedWordNode TreeN.zero t (appL s [c]),d⟩ (r248Ancestor o t b A)
      (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w) =
      TreeR.ofQ (r248Coeff b A c s * (𝟙 + -omegaNoteDecay (TreeN.succ b) (r248Scan b w))) := by
  unfold r241SectorInput r248Ancestor
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_comp,omegaPinnedRealRebase_potential,
    r248_root_pinned b t _ A hA,r248_root_pinned b t _ A hA]
  change TreeR.ofQ (r248Mode b t A (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w)) +
    -TreeR.ofQ (r248Mode b t A (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) [])) = _
  rw [r248_mode_path b t A c s w,r248_mode_path b t A c s []]
  change TreeR.ofQ (A c.idx * (𝟙 + -omegaNoteDecay (TreeN.succ b) (Word.depth (appL s [c]) + r248Scan b w))) +
    -TreeR.ofQ (A c.idx * (𝟙 + -omegaNoteDecay (TreeN.succ b) (Word.depth (appL s [c]) + TreeN.zero))) = _
  rw [TreeN.add_zero (Word.depth (appL s [c])),r248_decay_add,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r246_alg_input _ _ _)

theorem r248_compression_factor (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : R174Vector o) (s t : TreeR QStar)
    (hx : omegaHaarCompletion_reminimize o a X = X) (hy : omegaHaarCompletion_reminimize o a Y = Y)
    (hqx : omegaHaarCompletion_reminimize o d X = omegaHaarCompletion_scale o s Z)
    (hqy : omegaHaarCompletion_reminimize o d Y = omegaHaarCompletion_scale o t Z) :
    omegaHaarCompletion_pair o X (omegaHaarAngle o a d Y) = s*(t*omegaHaarCompletion_energy o Z) := by
  rw [r246_compression_pair o a d X Y hx hy,hqx,hqy,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self]

end LocalStar.Rootless
