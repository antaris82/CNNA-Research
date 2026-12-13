import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R242_BINARY_RETURN.R242C_QLift
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull
import RESEARCH_R245_BINARY_Q_RANK.R245_MiddleRank
import RESEARCH_R245_BINARY_Q_RANK.R245C_EndpointProjectors

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r246_cert_input : polyCheck
  (((PE.var TreeN.zero)*(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))+
    (-((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))))
  (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
theorem r246_alg_input (a e f : QStar) : a*(𝟙 + -(e*f))+ -(a*(𝟙 + -e)) = (a*e)*(𝟙 + -f) :=
  polyCheck_sound (ρ := lookup [a,e,f]) r246_cert_input

abbrev R246BinaryWord := Word (Child (TreeN.succ TreeN.one))

def r246Ancestor (p t : OmegaNode TreeN.zero) : R174Vector p :=
  omegaHaarCompletion_rebase t p (r229Witness t)

def r246Coeff (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) : QStar :=
  omegaHaarWitnessBinaryAmplitude c * eps (K := QStar) (Word.depth (appL s [c]))

def r246Scale (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) : QStar :=
  r246Coeff c s + r246Coeff c s

def r246Anchor (t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (b : TreeN) : OmegaHaarAnchorIndex :=
  ⟨omegaSelectedWordNode TreeN.zero t (appL s [c]), TreeN.succ b⟩

theorem r246_scan_append (w : Word TreeN) (s : R246BinaryWord) :
    omegaSectorScan (TreeN.succ TreeN.one) (appL w (ArityEmbedding.wordOmega s)) =
      ((omegaSectorScan (TreeN.succ TreeN.one) w).1, Word.depth s + r242Scan w) := by
  induction w with
  | nil =>
    change omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega s) = (true,Word.depth s + TreeN.zero)
    rw [omegaSectorScan_selected,TreeN.add_zero]
  | cons c w ih =>
    change (if (omegaSectorScan (TreeN.succ TreeN.one) (appL w (ArityEmbedding.wordOmega s))).1 = true ∧
      TreeN.PathLT c (TreeN.succ TreeN.one) then
      (true,TreeN.succ (omegaSectorScan (TreeN.succ TreeN.one) (appL w (ArityEmbedding.wordOmega s))).2)
      else (false,(omegaSectorScan (TreeN.succ TreeN.one) (appL w (ArityEmbedding.wordOmega s))).2)) = _
    rw [ih]
    by_cases h : (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one)
    · rw [ite_eq_left h]
      have hs : omegaSectorScan (TreeN.succ TreeN.one) (c::w) = (true,TreeN.succ (r242Scan w)) := by
        change (if (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one) then
          (true,TreeN.succ (r242Scan w)) else (false,r242Scan w)) = _
        rw [ite_eq_left h]
      change _ = ((omegaSectorScan (TreeN.succ TreeN.one) (c::w)).1,
        Word.depth s + (omegaSectorScan (TreeN.succ TreeN.one) (c::w)).2)
      rw [hs,TreeN.add_succ]
    · rw [ite_eq_right h]
      have hs : omegaSectorScan (TreeN.succ TreeN.one) (c::w) = (false,r242Scan w) := by
        change (if (omegaSectorScan (TreeN.succ TreeN.one) w).1 = true ∧ TreeN.PathLT c (TreeN.succ TreeN.one) then
          (true,TreeN.succ (r242Scan w)) else (false,r242Scan w)) = _
        rw [ite_eq_right h]
      change _ = ((omegaSectorScan (TreeN.succ TreeN.one) (c::w)).1,
        Word.depth s + (omegaSectorScan (TreeN.succ TreeN.one) (c::w)).2)
      rw [hs]

theorem r246_first_suffix (w : Word TreeN) (c : TreeN) : omegaSectorFirst (appL w [c]) = c := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w => exact ih

theorem r246_wordOmega_append (u v : R246BinaryWord) :
    ArityEmbedding.wordOmega (appL u v) = appL (ArityEmbedding.wordOmega u) (ArityEmbedding.wordOmega v) := by
  unfold ArityEmbedding.wordOmega ArityEmbedding.mapWord
  exact mapL_appL _ _ _

theorem r246_first_path (w : Word TreeN) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) :
    omegaSectorFirst (appL w (ArityEmbedding.wordOmega (appL s [c]))) = c.idx := by
  rw [r246_wordOmega_append]
  change omegaSectorFirst (appL w (appL (ArityEmbedding.wordOmega s) [c.idx])) = _
  rw [← appL_assoc]
  exact r246_first_suffix _ _

theorem r246_mode_path (t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (w : Word TreeN) :
    r242BinaryMode t (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w) =
      omegaHaarWitnessBinaryAmplitude c * (𝟙 + -eps (K := QStar) (Word.depth (appL s [c]) + r242Scan w)) := by
  have he : omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w =
      omegaDescend TreeN.zero t (appL w (ArityEmbedding.wordOmega (appL s [c]))) :=
    (omegaDescend_appL_words TreeN.zero t w (ArityEmbedding.wordOmega (appL s [c]))).symm
  unfold r242BinaryMode
  rw [he,omegaShiftedHaarMode_descend,r246_scan_append,r246_first_path]
  have ha := congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) c
  change omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude c.idx = omegaHaarWitnessBinaryAmplitude c at ha
  rw [ha]
  unfold omegaNoteSectorProfile
  rw [r96D_decay1]

theorem r246_ancestor_input (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (b : TreeN) (w : Word TreeN) :
    r241SectorInput p (r246Anchor t c s b) (r246Ancestor p t)
      (omegaDescend TreeN.zero (r246Anchor t c s b).root w) =
      TreeR.ofQ (r246Coeff c s * (𝟙 + -eps (K := QStar) (r242Scan w))) := by
  unfold r241SectorInput r246Ancestor
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_comp,omegaPinnedRealRebase_potential,
    r242_witness_pinned,r242_witness_pinned]
  change TreeR.ofQ (r242BinaryMode t (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w)) +
    -TreeR.ofQ (r242BinaryMode t (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) [])) = _
  rw [r246_mode_path t c s w,r246_mode_path t c s []]
  change TreeR.ofQ (omegaHaarWitnessBinaryAmplitude c * (𝟙 + -eps (K := QStar) (Word.depth (appL s [c]) + r242Scan w))) +
    -TreeR.ofQ (omegaHaarWitnessBinaryAmplitude c * (𝟙 + -eps (K := QStar) (Word.depth (appL s [c]) + TreeN.zero))) = _
  rw [TreeN.add_zero (Word.depth (appL s [c])),eps_add (Word.depth (appL s [c])) (r242Scan w),← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r246_alg_input _ _ _)

theorem r246_coeff_nonzero (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) : r246Coeff c s ≠ 𝟘 := by
  unfold r246Coeff
  apply TField.mul_ne_zero'
  · unfold omegaHaarWitnessBinaryAmplitude
    by_cases hc : c.idx = TreeN.zero
    · rw [ite_eq_left hc]
      exact LocalStar.ne_zero_of_pos TOField.zero_lt_one
    · rw [ite_eq_right hc]
      intro h
      have hn := congrArg (fun x : QStar => -x) h
      rw [neg_neg,neg_zero] at hn
      exact LocalStar.ne_zero_of_pos TOField.zero_lt_one hn
  · exact LocalStar.ne_zero_of_pos (eps_pos _)

theorem r246_scale_nonzero (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) : r246Scale c s ≠ 𝟘 := by
  unfold r246Scale
  intro h
  have hh := congrArg (fun x : QStar => x*r242HalfQ) h
  change (r246Coeff c s+r246Coeff c s)*r242HalfQ = 𝟘*r242HalfQ at hh
  rw [r242_alg_scaled_half,r242_half_twice,mul_one,zero_mul] at hh
  exact r246_coeff_nonzero c s hh

theorem r246_input_normalized (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (b : TreeN)
    (w : Word (Child (r228Q b))) :
    r241SectorInput p (r246Anchor t c s b) (r246Ancestor p t) (omegaSelectedWordNode TreeN.zero (r246Anchor t c s b).root w) =
      TreeR.ofQ (r246Scale c s * (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w))))) := by
  refine (r246_ancestor_input p t c s b (ArityEmbedding.wordOmega w)).trans ?_
  unfold r246Scale
  rw [← mul_assoc,r242_alg_scaled_half,r242_half_twice,mul_one]

def r246Profile (p root : OmegaNode TreeN.zero) (b : TreeN) : R174Vector p :=
  omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include ⟨root,TreeN.succ b⟩ (r242QStage root b))

theorem r246_project_ancestor (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (b : TreeN) :
    omegaHaarCompletion_reminimize p (r246Anchor t c s b) (r246Ancestor p t) =
      omegaHaarCompletion_scale p (TreeR.ofQ (r246Scale c s)) (r246Profile p (r246Anchor t c s b).root b) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hp := r242_q_projection_scaled p (r246Anchor t c s b).root b (r246Ancestor p t) (r246Scale c s)
    (r246_scale_nonzero c s) (r242C_qLiftFormula _ b) (r246_input_normalized p t c s b) v
  refine hp.trans ?_
  rw [omegaHaarCompletion_scale_pinned,omegaPinnedRealScale_potential]
  unfold r246Profile
  rw [omegaHaarCompletion_includeUnion_pinned] <;> rfl

theorem r246_profile_energy (p root : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_energy p (r246Profile p root b) = TreeR.ofQ (r244Lambda b) := by
  have h := omegaHaarAngle_pair_energy p (omegaHaarWitnessBinaryIndex p) (r244Index p b) (r229Witness p)
  rw [r244C_compression,omegaHaarCompletion_pair_scale_right,r230_W_pair_one,mul_one,
    (r244C_angleMode p b).1,omegaHaarCompletion_reminimize_energy,r244_stage] at h
  unfold r246Profile
  rw [omegaHaarCompletion_energy_includeUnion]
  change omegaHaarStageEnergy (TreeN.succ b) (r242QStage root b) = _
  exact h.symm

theorem r246_ancestor_unit (p t : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair p (r246Ancestor p t) (r246Ancestor p t) = 𝟙 := by
  rw [omegaHaarCompletion_pair_self]
  unfold r246Ancestor
  rw [omegaHaarCompletion_energy_rebase,← omegaHaarCompletion_pair_self]
  exact r230_W_pair_one t

theorem r246_ancestor_fixed (p t : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE (omegaHaarWitnessBinaryIndex t) a) :
    omegaHaarCompletion_reminimize p a (r246Ancestor p t) = r246Ancestor p t := by
  have hf : omegaHaarCompletion_reminimize p (omegaHaarWitnessBinaryIndex t) (r246Ancestor p t) = r246Ancestor p t := by
    unfold r246Ancestor
    rw [← omegaHaarCompletion_reminimize_rebase,omegaHaarBinarySpectralVector_fixed]
  calc
    _ = omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p (omegaHaarWitnessBinaryIndex t) (r246Ancestor p t)) := by rw [hf]
    _ = omegaHaarCompletion_reminimize p (omegaHaarWitnessBinaryIndex t) (r246Ancestor p t) :=
      omegaHaarCompletion_reminimize_nested_up p _ _ h _
    _ = _ := hf

theorem r246_compression_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (X Y : R174Vector p)
    (hx : omegaHaarCompletion_reminimize p a X = X) (hy : omegaHaarCompletion_reminimize p a Y = Y) :
    omegaHaarCompletion_pair p X (omegaHaarAngle p a d Y) =
      omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p d X) (omegaHaarCompletion_reminimize p d Y) := by
  unfold omegaHaarAngle
  rw [hy,← omegaHaarCompletion_reminimize_selfAdjoint p a X,hx]
  calc
    _ = omegaHaarCompletion_pair p X (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p d Y)) := by
      rw [omegaHaarCompletion_reminimize_idem]
    _ = _ := (omegaHaarCompletion_reminimize_selfAdjoint p d X (omegaHaarCompletion_reminimize p d Y)).symm

theorem r246_ancestor_matrix_entry (p t u : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (c f : Child (TreeN.succ TreeN.one)) (s w : R246BinaryWord) (b : TreeN)
    (ht : OmegaHaarAnchorLE (omegaHaarWitnessBinaryIndex t) a)
    (hu : OmegaHaarAnchorLE (omegaHaarWitnessBinaryIndex u) a)
    (he : (r246Anchor t c s b).root = (r246Anchor u f w b).root) :
    omegaHaarCompletion_pair p (r246Ancestor p t) (omegaHaarAngle p a (r246Anchor t c s b) (r246Ancestor p u)) =
      TreeR.ofQ (r246Scale c s) * (TreeR.ofQ (r246Scale f w) * TreeR.ofQ (r244Lambda b)) := by
  have hd : r246Anchor t c s b = r246Anchor u f w b :=
    congrArg (fun root => (⟨root,TreeN.succ b⟩ : OmegaHaarAnchorIndex)) he
  rw [r246_compression_pair p a _ _ _ (r246_ancestor_fixed p t a ht) (r246_ancestor_fixed p u a hu),
    r246_project_ancestor p t c s b]
  have hp : omegaHaarCompletion_reminimize p (r246Anchor t c s b) (r246Ancestor p u) =
      omegaHaarCompletion_scale p (TreeR.ofQ (r246Scale f w)) (r246Profile p (r246Anchor t c s b).root b) := by
    rw [hd,r246_project_ancestor]
  rw [hp,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_self,r246_profile_energy]

theorem r246_binary_input (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s w : R246BinaryWord) :
    r241SectorInput p (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero t (appL s [c]))) (r246Ancestor p t)
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w) =
      TreeR.ofQ (r246Coeff c s*(𝟙 + -eps (K := QStar) (Word.depth w))) := by
  have h := r246_ancestor_input p t c s TreeN.zero (ArityEmbedding.wordOmega w)
  change r241SectorInput p (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero t (appL s [c]))) (r246Ancestor p t)
    (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero t (appL s [c])) w) = _ at h
  unfold r242Scan at h
  rw [omegaSectorScan_selected] at h
  exact h

theorem r246_sectorInput_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (v : OmegaNode TreeN.zero) :
    r241SectorInput p a (omegaHaarCompletion_zero p) v = 𝟘 := by
  have h := r242_input_scale p a (omegaHaarCompletion_zero p) 𝟘 v
  rw [TreeR.ofQ_zero,omegaHaarCompletion_scale_zero,zero_mul] at h
  exact h

private theorem r246_cert_residual : polyCheck (((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))+(-(PE.var TreeN.zero))) (-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r246_alg_residual (a e : QStar) : a*(𝟙 + -e)+ -a = -(a*e) :=
  polyCheck_sound (ρ := lookup [a,e]) r246_cert_residual

theorem r246_ancestor_tail_square (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) (j k : TreeN)
    (h : TreeN.PathLE k j) :
    (-(r246Coeff c s*eps (K := QStar) j))*(-(r246Coeff c s*eps (K := QStar) j)) ≤ eps (K := QStar) k*eps k := by
  have hb := r243_weighted_bound (a := eps (K := QStar) (Word.depth (appL s [c])))
    ⟨eps_nonneg _,eps_le_one _⟩ (eps_nonneg (K := QStar) j) (eps_le_eps h)
  unfold r246Coeff omegaHaarWitnessBinaryAmplitude
  by_cases hc : c.idx = TreeN.zero
  · rw [ite_eq_left hc,one_mul]
    exact r243_neg_square hb
  · simp only [ite_eq_right hc,neg_mul,one_mul,neg_neg]
    exact TOField.mul_le_mul hb.1 hb.2 hb.1 hb.2

theorem r246_ancestor_descendant_zero (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) :
    omegaHaarCompletion_reminimize p (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero t (appL s [c]))) (r246Ancestor p t) =
      omegaHaarCompletion_zero p := by
  let u := omegaSelectedWordNode TreeN.zero t (appL s [c])
  let a := omegaHaarWitnessBinaryIndex u
  have h := r242_reminimize_of_offset_eventual p a (r246Ancestor p t) (omegaHaarCompletion_zero p) (r246Coeff c s) TreeN.zero (by
    intro k w hk
    dsimp only
    change TreeN.PathLE k (Word.depth w) at hk
    change (r241SectorInput p a (r246Ancestor p t) (omegaSelectedWordNode TreeN.zero u w) +
      -(r241SectorInput p a (omegaHaarCompletion_zero p) (omegaSelectedWordNode TreeN.zero u w)+TreeR.ofQ (r246Coeff c s)))*
      (r241SectorInput p a (r246Ancestor p t) (omegaSelectedWordNode TreeN.zero u w) +
      -(r241SectorInput p a (omegaHaarCompletion_zero p) (omegaSelectedWordNode TreeN.zero u w)+TreeR.ofQ (r246Coeff c s))) ≤ _
    have he := r246_binary_input p t c s w
    change r241SectorInput p a (r246Ancestor p t) (omegaSelectedWordNode TreeN.zero u w) = _ at he
    rw [he,r246_sectorInput_zero,zero_add,← TreeR.ofQ_neg,← TreeR.ofQ_add,r246_alg_residual]
    exact r243_real_square_ofQ k (r246_ancestor_tail_square c s (Word.depth w) k hk))
  rw [omegaHaarCompletion_reminimize_zero] at h
  exact h

theorem r246_ancestor_orthogonal (p t : OmegaNode TreeN.zero) (c : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) :
    omegaHaarCompletion_pair p (r246Ancestor p t) (r246Ancestor p (omegaSelectedWordNode TreeN.zero t (appL s [c]))) = 𝟘 := by
  let u := omegaSelectedWordNode TreeN.zero t (appL s [c])
  let a := omegaHaarWitnessBinaryIndex u
  have hf := r246_ancestor_fixed p u a ⟨TreeN.le_refl _,OmegaSelectedWordReach.origin⟩
  have h := omegaHaarCompletion_reminimize_selfAdjoint p a (r246Ancestor p t) (r246Ancestor p u)
  rw [r246_ancestor_descendant_zero p t c s,hf,omegaHaarCompletion_pair_zero_left] at h
  exact h.symm

private theorem r246_cert_diff : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var TreeN.zero)+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))) = true := by decide +kernel
private theorem r246_alg_diff (l x z r : TreeR QStar) : (l*x+z)+ -(r*x+z) = (l+ -r)*x :=
  polyCheck_sound (ρ := lookup [l,x,z,r]) r246_cert_diff

theorem r246_depth_one_compression_difference (o : OmegaNode TreeN.zero) (b d : TreeN) (X : R174Vector o) :
    omegaHaarCompletion_difference o (r245A o b X) (r245A o d X) =
      omegaHaarCompletion_scale o (r245L b + -r245L d) (r245CEmid o d X) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_difference_right,← r245C_A_reconstruct o b X,← r245C_A_reconstruct o d X,
    r245C_E_middle_q_independent o b d,r245C_E_one_q_independent o b d]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r246_alg_diff _ _ _ _

end LocalStar.Rootless
