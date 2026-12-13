import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R242_BINARY_RETURN.R242C_QLift
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R245_BINARY_Q_RANK.R245C_EndpointProjectors
import RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R246C – Invarianz des binären Ahnenraums, explizite Matrix und Eigenpaar bei beliebiger relativer Tiefe

Eichanker und binärer Anker `o`, Pfadwort `π` (jüngster Buchstabe vorn), tieferer q-Anker `d = node o π`,
`P` binäre Projektion bei `o`, `Q` q-Projektion bei `d`, `A = PQP`, `Z_d` gepinntes q-Profil (`r246Profile`).
* Blockklassifikation relativ zum Pfad: am/unter `d`, echter Vorfahr, disjunkt.
* `r246C_profile_projection`: `P Z_d = λ₁ · η_π`, `η_π = Σ_t s_t U_t` (dyadisch, signiert), Beweis über
  das Dichtheitskriterium `r245C_zero_of_block_orth`.
* `r246C_ancestor_action`: `A U_t = s_t λ₁ η_π` (Invarianz des Ahnenraums, Matrix `B_ij = s_i s_j λ₁`).
* `r246C_eta_eigen`: `A η_π = Λ_k λ₁ η_π`, `Λ_{k+1} = Λ_k/4 + 1`, `3Λ_k = 4(1−4^{−k})`. -/

abbrev r246CU (o : OmegaNode TreeN.zero) (w : R246BinaryWord) : R174Vector o :=
  r246Ancestor o (omegaSelectedWordNode TreeN.zero o w)

abbrev r246CV (o : OmegaNode TreeN.zero) (w : R246BinaryWord) (A : TreeN → QStar) : R174Vector o :=
  r228Block o (omegaHaarWitnessBinaryIndex o) w A

/-! ## Blockwurzel als skalierte Ahnenmode -/

theorem r246C_root_scale (o : OmegaNode TreeN.zero) (w : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r246CV o w A = omegaHaarCompletion_scale o (TreeR.ofQ (A TreeN.zero)) (r246CU o w) := by
  show r228Block o (omegaHaarWitnessBinaryIndex o) w A = _
  rw [r228_block_reanchor o (omegaHaarWitnessBinaryIndex o) w A hA]
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  rw [omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  intro v
  unfold r228Block
  refine (r228_finite_pinned_at o _ _ _ v).trans ?_
  dsimp only [r246CU]
  unfold r246Ancestor
  rw [omegaPinnedRealScale_potential,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_potential,
    r242_witness_pinned,r242_witness_pinned]
  change TreeR.ofQ (omegaHaarFiniteLift TreeN.zero (omegaSelectedWordNode TreeN.zero o w) (r228BlockPot TreeN.zero [] A) v) +
    -TreeR.ofQ (omegaHaarFiniteLift TreeN.zero (omegaSelectedWordNode TreeN.zero o w) (r228BlockPot TreeN.zero [] A) o) = _
  unfold r228BlockPot
  rw [r228_blockLift TreeN.zero _ [] A hA]
  dsimp only
  rw [r228_binary_amplitude_scale A hA,r228_shifted_scale,r228_shifted_scale,TreeR.ofQ_mul,TreeR.ofQ_mul,
    ← mul_neg,← left_distrib]
  rfl

/-! ## Disjunkte Kegel -/

theorem r246C_pair_disjoint (o : OmegaNode TreeN.zero) (x y : OmegaHaarAnchorIndex) (X Y : R174Vector o)
    (hX : omegaHaarCompletion_reminimize o x X = X) (hY : omegaHaarCompletion_reminimize o y Y = Y)
    (hd : ∀ v, OmegaInCone TreeN.zero x.root v → ¬ OmegaInCone TreeN.zero y.root v) :
    omegaHaarCompletion_pair o X Y = 𝟘 := by
  have hz := omegaHaarCompletion_reminimize_disjoint_zero o y x X (by
    intro e
    letI := omegaConeDecidable y.root e.1
    by_cases he : OmegaInCone TreeN.zero y.root e.1
    · right
      intro n hn
      exact hd e.1 (r227_cut_parent_in_cone _ _ _ e hn) he
    · left
      intro n hn
      exact he (r227_cut_parent_in_cone _ _ _ e hn))
  rw [hX] at hz
  rw [← hY,← omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_left]

/-! ## Ahnenmode gegen Block -/

private theorem r246C_cons_suffix (c : Child (TreeN.succ TreeN.one)) (t : R246BinaryWord) :
    ∃ s : R246BinaryWord, ∃ c' : Child (TreeN.succ TreeN.one), c :: t = appL s [c'] := by
  cases r228_word_empty_or_suffix (c :: t) with
  | inl h => cases h
  | inr h => exact h

theorem r246C_ancestor_fixed_bin (o : OmegaNode TreeN.zero) (w : R246BinaryWord) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r246CU o w) = r246CU o w :=
  r246_ancestor_fixed o _ _ ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image TreeN.zero o _ _).mpr ⟨w,rfl⟩⟩

theorem r246C_block_fixed_self (o : OmegaNode TreeN.zero) (w : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero o w)) (r246CV o w A) =
      r246CV o w A :=
  r228_block_fixed_in_ancestor o (omegaHaarWitnessBinaryIndex o) _ w A hA (omegaHaarAnchorLE_refl _)

/-- Eine Ahnenmode und ein Block an verschiedenen Wurzeln sind orthogonal. -/
theorem r246C_ancestor_block_zero (o : OmegaNode TreeN.zero) (w w' : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) (hne : w ≠ w') :
    omegaHaarCompletion_pair o (r246CU o w') (r246CV o w A) = 𝟘 := by
  rcases omegaHaarWordsSeparated_of_ne o w w' hne with hd | ⟨t,c,ht⟩ | ⟨t,c,ht⟩
  · apply r246C_pair_disjoint o (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero o w'))
      (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero o w))
    · exact r246_ancestor_fixed o _ _ (omegaHaarAnchorLE_refl _)
    · exact r246C_block_fixed_self o w A hA
    · intro v hv hv'
      exact hd v hv' hv
  · -- Ahnenmode tiefer als Block
    obtain ⟨s,c',hs⟩ := r246C_cons_suffix c t
    rw [r246C_root_scale o w A hA,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm]
    have hn : omegaSelectedWordNode TreeN.zero o w' =
        omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o w) (appL s [c']) := by
      rw [ht,hs,omegaSelectedWordNode_appL]
    have h := r246_ancestor_orthogonal o (omegaSelectedWordNode TreeN.zero o w) c' s
    rw [← hn] at h
    change omegaHaarCompletion_pair o (r246CU o w) (r246CU o w') = 𝟘 at h
    rw [h,mul_zero]
  · -- Block tiefer als Ahnenmode
    obtain ⟨s,c',hs⟩ := r246C_cons_suffix c t
    have hn : omegaSelectedWordNode TreeN.zero o w =
        omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o w') (appL s [c']) := by
      rw [ht,hs,omegaSelectedWordNode_appL]
    have hz := r246_ancestor_descendant_zero o (omegaSelectedWordNode TreeN.zero o w') c' s
    rw [← hn] at hz
    rw [← r246C_block_fixed_self o w A hA,← omegaHaarCompletion_reminimize_selfAdjoint]
    change omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o _ (r246CU o w')) _ = 𝟘
    rw [hz,omegaHaarCompletion_pair_zero_left]

end LocalStar.Rootless

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! ## Skalare Pfadkoeffizienten -/

theorem r246C_scale_nil (c : Child (TreeN.succ TreeN.one)) : r246Scale c [] = omegaHaarWitnessBinaryAmplitude c := by
  unfold r246Scale r246Coeff
  change omegaHaarWitnessBinaryAmplitude c*r242HalfQ+omegaHaarWitnessBinaryAmplitude c*r242HalfQ = _
  rw [← left_distrib,r242_half_twice,mul_one]

private theorem r246C_cert_cons : polyCheck
    (((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+
      ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))
    ((PE.var (TreeN.succ TreeN.zero))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+
      ((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel

theorem r246C_scale_cons (c x : Child (TreeN.succ TreeN.one)) (s : R246BinaryWord) :
    r246Scale c (x :: s) = r242HalfQ*r246Scale c s := by
  unfold r246Scale r246Coeff
  change omegaHaarWitnessBinaryAmplitude c*eps (K := QStar) (TreeN.succ (Word.depth (appL s [c])))+
    omegaHaarWitnessBinaryAmplitude c*eps (K := QStar) (TreeN.succ (Word.depth (appL s [c]))) = _
  rw [r242_eps_succ]
  exact polyCheck_sound (ρ := lookup [omegaHaarWitnessBinaryAmplitude c,r242HalfQ,eps (K := QStar) (Word.depth (appL s [c]))])
    r246C_cert_cons

theorem r246C_amp_sq (c : Child (TreeN.succ TreeN.one)) :
    omegaHaarWitnessBinaryAmplitude c*omegaHaarWitnessBinaryAmplitude c = 𝟙 := by
  unfold omegaHaarWitnessBinaryAmplitude
  by_cases hc : c.idx = TreeN.zero
  · rw [ite_eq_left hc,mul_one]
  · rw [ite_eq_right hc,neg_mul_neg,mul_one]

/-! ## Der dyadische Ahnenvektor η_π -/

def r246CEta (o : OmegaNode TreeN.zero) : R246BinaryWord → R174Vector o
  | [] => omegaHaarCompletion_zero o
  | x :: π => omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ r242HalfQ) (r246CEta o π))
      (omegaHaarCompletion_scale o (TreeR.ofQ (omegaHaarWitnessBinaryAmplitude x)) (r246CU o π))

theorem r246C_eta_cons (o : OmegaNode TreeN.zero) (x : Child (TreeN.succ TreeN.one)) (π : R246BinaryWord) :
    r246CEta o (x :: π) = omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ r242HalfQ) (r246CEta o π))
      (omegaHaarCompletion_scale o (TreeR.ofQ (omegaHaarWitnessBinaryAmplitude x)) (r246CU o π)) := rfl

theorem r246C_eta_fixed (o : OmegaNode TreeN.zero) (π : R246BinaryWord) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r246CEta o π) = r246CEta o π := by
  induction π with
  | nil => exact omegaHaarCompletion_reminimize_zero o _
  | cons x π ih =>
    rw [r246C_eta_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ih,r246C_ancestor_fixed_bin]

private theorem r246C_not_self_anc (w : R246BinaryWord) : ¬ ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one),
    w = appL (appL s [c]) w := by
  intro h
  obtain ⟨s,c,hs⟩ := h
  have he := WordAlg.appL_eq_self hs.symm
  cases s with
  | nil => cases he
  | cons y s => cases he

/-- Blöcke, deren Wurzel kein echter Vorfahr von `d` ist, sind zu `η_π` orthogonal. -/
theorem r246C_eta_pair_off (o : OmegaNode TreeN.zero) (π w : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘)
    (h : ¬ ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), π = appL (appL s [c]) w) :
    omegaHaarCompletion_pair o (r246CEta o π) (r246CV o w A) = 𝟘 := by
  induction π with
  | nil => exact omegaHaarCompletion_pair_zero_left o _
  | cons x π ih =>
    have h1 : ¬ ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), π = appL (appL s [c]) w := by
      intro hh
      obtain ⟨s,c,hs⟩ := hh
      exact h ⟨x :: s,c,by rw [hs]; rfl⟩
    have h2 : w ≠ π := by
      intro he
      exact h ⟨[],x,by rw [he]; rfl⟩
    rw [r246C_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,ih h1,r246C_ancestor_block_zero o w π A hA h2,mul_zero,mul_zero,add_zero]

private theorem r246C_cert_anc : polyCheck ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))
    ((PE.var (TreeN.succ TreeN.zero))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

/-- Blöcke an einem echten Vorfahren `w` (Pfad `π = (s·c)·w`) paaren mit `η_π` zum Pfadkoeffizienten. -/
theorem r246C_eta_pair_anc (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r246CEta o (appL (appL s [c]) w)) (r246CV o w A) =
      TreeR.ofQ (A TreeN.zero)*TreeR.ofQ (r246Scale c s) := by
  induction s with
  | nil =>
    change omegaHaarCompletion_pair o (r246CEta o (c :: w)) (r246CV o w A) = _
    rw [r246C_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,r246C_eta_pair_off o w w A hA (r246C_not_self_anc w),
      r246C_root_scale o w A hA,omegaHaarCompletion_pair_scale_right,r246_ancestor_unit,mul_zero,zero_add,mul_one,
      r246C_scale_nil,mul_comm]
  | cons x s ih =>
    change omegaHaarCompletion_pair o (r246CEta o (x :: appL (appL s [c]) w)) (r246CV o w A) = _
    have hne : w ≠ appL (appL s [c]) w := fun he => r246C_not_self_anc w ⟨s,c,he⟩
    rw [r246C_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,ih,r246C_ancestor_block_zero o w _ A hA hne,mul_zero,add_zero,
      r246C_scale_cons,TreeR.ofQ_mul]
    exact polyCheck_sound (ρ := lookup [TreeR.ofQ r242HalfQ,TreeR.ofQ (A TreeN.zero),TreeR.ofQ (r246Scale c s)]) r246C_cert_anc

end LocalStar.Rootless

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! ## Hilfen: Kürzung -/

theorem r246C_scale_cancel (o : OmegaNode TreeN.zero) (r : QStar) (hr : r ≠ 𝟘) (X Y : R174Vector o)
    (h : omegaHaarCompletion_scale o (TreeR.ofQ r) X = omegaHaarCompletion_scale o (TreeR.ofQ r) Y) : X = Y := by
  have h2 := congrArg (omegaHaarCompletion_scale o (TreeR.ofQ (inv r))) h
  rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul,inv_mul_cancel' hr,
    TreeR.ofQ_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one] at h2
  exact h2

theorem r246C_real_cancel (r : QStar) (hr : r ≠ 𝟘) (x : TreeR QStar) (h : TreeR.ofQ r*x = 𝟘) : x = 𝟘 := by
  have h2 := congrArg (fun y : TreeR QStar => TreeR.ofQ (inv r)*y) h
  rw [← mul_assoc,← TreeR.ofQ_mul,inv_mul_cancel' hr,TreeR.ofQ_one,one_mul,mul_zero] at h2
  exact h2

/-! ## Das q-Profil am tieferen Anker -/

/-- `Q U_w = s · Z_d` für einen echten Vorfahren `w` von `d = node o ((s·c)·w)`. -/
theorem r246C_Q_ancestor (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩ (r246CU o w) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r246Scale c s))
        (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w)) b) := by
  rw [omegaSelectedWordNode_appL]
  exact r246_project_ancestor o (omegaSelectedWordNode TreeN.zero o w) c s b

theorem r246C_Q_profile (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩
        (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w)) b) =
      r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w)) b := by
  have hi := omegaHaarCompletion_reminimize_idem o
    ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩ (r246CU o w)
  rw [r246C_Q_ancestor,omegaHaarCompletion_reminimize_scale] at hi
  exact r246C_scale_cancel o _ (r246_scale_nonzero c s) _ _ hi

theorem r246C_profile_self (o root : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_pair o (r246Profile o root b) (r246Profile o root b) = TreeR.ofQ (r244Lambda b) := by
  rw [omegaHaarCompletion_pair_self,r246_profile_energy]

theorem r246C_profile_ancestor_pair (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) :
    omegaHaarCompletion_pair o (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w)) b) (r246CU o w) =
      TreeR.ofQ (r246Scale c s)*TreeR.ofQ (r244Lambda b) := by
  rw [← r246C_Q_profile o s c w b,omegaHaarCompletion_reminimize_selfAdjoint,r246C_Q_ancestor,
    omegaHaarCompletion_pair_scale_right,r246C_profile_self]

private theorem r246C_ne_of_below (w : R246BinaryWord) (u s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one)) :
    appL u (appL (appL s [c]) w) ≠ w := by
  intro h
  rw [← appL_assoc] at h
  have he := WordAlg.appL_eq_self h
  cases u with
  | nil => cases s with
    | nil => cases he
    | cons y s => cases he
  | cons y u => cases he

theorem r246C_ne_ext (x : R246BinaryWord) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (u : R246BinaryWord) : appL (appL s [c]) (appL u x) ≠ x := by
  intro h
  rw [← appL_assoc] at h
  have he := WordAlg.appL_eq_self h
  cases s with
  | nil => cases he
  | cons y s => cases he

/-- Blöcke am oder unter dem tieferen Anker sind zum Profil orthogonal. -/
theorem r246C_profile_below_zero (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) (u : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w)) b)
      (r246CV o (appL u (appL (appL s [c]) w)) A) = 𝟘 := by
  let π := appL (appL s [c]) w
  have hQV : omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩ (r246CV o (appL u π) A) =
      r246CV o (appL u π) A := by
    apply r228_block_fixed_in_ancestor o (omegaHaarWitnessBinaryIndex o) _ (appL u π) A hA
    refine ⟨TreeN.zero_le _,(omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨r228QWord b u,?_⟩⟩
    rw [r242_q_word_node]
    exact (omegaSelectedWordNode_appL TreeN.zero o u π).symm
  apply r246C_real_cancel (r246Scale c s) (r246_scale_nonzero c s)
  rw [← omegaHaarCompletion_pair_scale_left,← r246C_Q_ancestor,omegaHaarCompletion_reminimize_selfAdjoint]
  change omegaHaarCompletion_pair o (r246CU o w)
    (omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩ (r246CV o (appL u π) A)) = 𝟘
  rw [hQV]
  exact r246C_ancestor_block_zero o (appL u π) w A hA (r246C_ne_of_below w u s c)

/-- Konstruktive Trichotomie einer Blockwurzel relativ zum Pfad (ohne `Classical`). -/
theorem r246C_trichotomy (o : OmegaNode TreeN.zero) (π wb : R246BinaryWord) :
    (∃ u : R246BinaryWord, wb = appL u π) ∨
    (∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), π = appL (appL s [c]) wb) ∨
    (∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) v) := by
  letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o π) (omegaSelectedWordNode TreeN.zero o wb)
  by_cases h1 : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (omegaSelectedWordNode TreeN.zero o wb)
  · exact Or.inl ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mp h1)
  · letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o wb) (omegaSelectedWordNode TreeN.zero o π)
    by_cases h2 : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) (omegaSelectedWordNode TreeN.zero o π)
    · obtain ⟨ρ,hρ⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o wb π).mp h2
      cases r228_word_empty_or_suffix ρ with
      | inl h =>
        subst h
        exact (h1 ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mpr ⟨[],hρ.symm⟩)).elim
      | inr h =>
        obtain ⟨s,c,hs⟩ := h
        exact Or.inr (Or.inl ⟨s,c,by rw [hρ,hs]⟩)
    · refine Or.inr (Or.inr ?_)
      intro v hv hv'
      cases omegaSelectedCone_overlap_comparable TreeN.zero o π wb v hv hv' with
      | inl h => exact h2 ((omegaSelectedCone_iff_suffix TreeN.zero o wb π).mpr h)
      | inr h => exact h1 ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mpr h)

/-! ## Hauptsatz: binäre Projektion des q-Profils -/

private theorem r246C_cert_cancel : polyCheck
    (((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+
      (-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))))
    PE.zero = true := by decide +kernel

/-- **R246C, Hauptsatz.** `P Z_d = λ₁ · η_π`: das binäre Bild des q-Profils liegt im Ahnenraum. -/
theorem r246C_profile_projection (o : OmegaNode TreeN.zero) (s0 : R246BinaryWord) (c0 : Child (TreeN.succ TreeN.one))
    (w0 : R246BinaryWord) (b : TreeN) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o)
        (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0)) b) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)) (r246CEta o (appL (appL s0 [c0]) w0)) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r245C_zero_of_block_orth o
  · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
      omegaHaarCompletion_reminimize_scale,r246C_eta_fixed]
  · intro wb A hA
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_reminimize_selfAdjoint,r228_block_fixed o (omegaHaarWitnessBinaryIndex o) wb A]
    change omegaHaarCompletion_pair o (r246Profile o (omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0)) b)
        (r246CV o wb A) + -(TreeR.ofQ (r244Lambda b)*omegaHaarCompletion_pair o (r246CEta o (appL (appL s0 [c0]) w0)) (r246CV o wb A)) = 𝟘
    rcases r246C_trichotomy o (appL (appL s0 [c0]) w0) wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
    · have hna : ¬ ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), appL (appL s0 [c0]) w0 = appL (appL s [c]) wb := by
        intro hh
        obtain ⟨s,c,hs⟩ := hh
        rw [hu] at hs
        exact r246C_ne_ext _ s c u hs.symm
      rw [r246C_eta_pair_off o _ wb A hA hna,hu,r246C_profile_below_zero o s0 c0 w0 b u A hA,mul_zero,neg_zero,add_zero]
    · rw [hs,r246C_eta_pair_anc o s c wb A hA,r246C_root_scale o wb A hA,omegaHaarCompletion_pair_scale_right,
        r246C_profile_ancestor_pair]
      exact polyCheck_sound (ρ := lookup [TreeR.ofQ (A TreeN.zero),TreeR.ofQ (r246Scale c s),TreeR.ofQ (r244Lambda b)])
        r246C_cert_cancel
    · have hna : ¬ ∃ s : R246BinaryWord, ∃ c : Child (TreeN.succ TreeN.one), appL (appL s0 [c0]) w0 = appL (appL s [c]) wb := by
        intro hh
        obtain ⟨s,c,hs⟩ := hh
        exact hd _ ⟨[],rfl⟩ ((omegaSelectedCone_iff_suffix TreeN.zero o wb _).mpr ⟨appL s [c],hs⟩)
      rw [r246C_eta_pair_off o _ wb A hA hna,mul_zero,neg_zero,add_zero]
      exact r246C_pair_disjoint o ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
        (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero o wb)) _ _
        (r246C_Q_profile o s0 c0 w0 b) (r246C_block_fixed_self o wb A hA) hd

/-! ## Invarianz des Ahnenraums -/

/-- **Ahnenwirkung.** `A U_w = (s_w λ₁) · η_π` für jeden echten Vorfahren `w` von `d = node o π`. -/
theorem r246C_ancestor_action (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩
        (r246CU o w) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r246Scale c s)*TreeR.ofQ (r244Lambda b)) (r246CEta o (appL (appL s [c]) w)) := by
  unfold omegaHaarAngle
  rw [r246C_ancestor_fixed_bin,r246C_Q_ancestor,omegaHaarCompletion_reminimize_scale,r246C_profile_projection,
    omegaHaarCompletion_scale_mul]

/-- Die kanonische binäre Wurzelamplitude als Blockamplitude. -/
abbrev r246CWitAmp : TreeN → QStar := omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude

theorem r246C_witAmp_balanced : FinSum.sumC (TreeN.succ TreeN.one) (fun c => r246CWitAmp c.idx) = 𝟘 := by
  have h : (fun c : Child (TreeN.succ TreeN.one) => r246CWitAmp c.idx) = omegaHaarWitnessBinaryAmplitude :=
    omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude
  rw [h]
  exact omegaHaarWitnessBinary_balanced

theorem r246C_witAmp_zero : r246CWitAmp TreeN.zero = 𝟙 :=
  congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) r96D_c0b

theorem r246C_block_witness (o : OmegaNode TreeN.zero) (w : R246BinaryWord) : r246CV o w r246CWitAmp = r246CU o w := by
  rw [r246C_root_scale o w r246CWitAmp r246C_witAmp_balanced,r246C_witAmp_zero,TreeR.ofQ_one,omegaHaarCompletion_scale_one]

theorem r246C_eta_pair_U (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) :
    omegaHaarCompletion_pair o (r246CEta o (appL (appL s [c]) w)) (r246CU o w) = TreeR.ofQ (r246Scale c s) := by
  rw [← r246C_block_witness,r246C_eta_pair_anc o s c w r246CWitAmp r246C_witAmp_balanced,r246C_witAmp_zero,
    TreeR.ofQ_one,one_mul]

/-- Matrixeintrag in den Ahnenkoordinaten: `E(U_v, A U_w) = s_w λ₁ s_v`. -/
theorem r246C_matrix_entry (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (s' : R246BinaryWord) (c' : Child (TreeN.succ TreeN.one)) (v : R246BinaryWord) (b : TreeN)
    (he : appL (appL s [c]) w = appL (appL s' [c']) v) :
    omegaHaarCompletion_pair o (r246CU o v)
      (omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩
        (r246CU o w)) =
      (TreeR.ofQ (r246Scale c s)*TreeR.ofQ (r244Lambda b))*TreeR.ofQ (r246Scale c' s') := by
  rw [r246C_ancestor_action,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm,he,r246C_eta_pair_U]

/-! ## Eigenpaar -/

def r246CLam : TreeN → QStar
  | [] => 𝟘
  | _ :: k => r242QuarterQ*r246CLam k + 𝟙

theorem r246C_scale_gen (x : Child (TreeN.succ TreeN.one)) (ρ : R246BinaryWord) :
    r246Scale x ρ = omegaHaarWitnessBinaryAmplitude x*eps (K := QStar) (Word.depth ρ) := by
  unfold r246Scale r246Coeff
  rw [r96E_depth_last,r242_eps_succ,← left_distrib,← right_distrib,r242_half_twice,one_mul]

-- h, e, L, l, a
private theorem r246C_cert_eig : polyCheck
    (((PE.var TreeN.zero)*((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+
      ((PE.var r242C_i4)*(((PE.var r242C_i4)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((((PE.var (TreeN.succ TreeN.zero))*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+
      (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var r242C_i4)*(PE.var r242C_i4))+(-PE.one)))) = true := by
  decide +kernel

theorem r246C_angle_zero (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    omegaHaarAngle o a d (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero]

/-- Wirkung von `A` (am tiefen Anker `node o (ρ·π₃)`) auf den Ahnenvektor des Teilpfades `π₃`. -/
theorem r246C_eta_action_gen (o : OmegaNode TreeN.zero) (b : TreeN) :
    ∀ (π3 ρ : R246BinaryWord),
      omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL ρ π3),TreeN.succ b⟩
          (r246CEta o π3) =
        omegaHaarCompletion_scale o (TreeR.ofQ ((eps (K := QStar) (Word.depth ρ)*r246CLam (Word.depth π3))*r244Lambda b))
          (r246CEta o (appL ρ π3)) := by
  intro π3
  induction π3 with
  | nil =>
    intro ρ
    change omegaHaarAngle o _ _ (omegaHaarCompletion_zero o) = omegaHaarCompletion_scale o
      (TreeR.ofQ ((eps (K := QStar) (Word.depth ρ)*𝟘)*r244Lambda b)) _
    rw [r246C_angle_zero,mul_zero,zero_mul,TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]
  | cons x π4 ih =>
    intro ρ
    have hassoc : appL ρ (x :: π4) = appL (appL ρ [x]) π4 := by
      rw [appL_assoc]
      rfl
    rw [hassoc,r246C_eta_cons,r227_angle_add,r227_angle_scale,r227_angle_scale,ih (appL ρ [x]),
      r246C_ancestor_action o ρ x π4 b,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
      ← omegaHaarCompletion_scale_add_scalar]
    apply congrArg (fun r => omegaHaarCompletion_scale o r (r246CEta o (appL (appL ρ [x]) π4)))
    rw [r246C_scale_gen,r96E_depth_last,r242_eps_succ,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    change _ = (eps (K := QStar) (Word.depth ρ)*(r242QuarterQ*r246CLam (Word.depth π4)+𝟙))*r244Lambda b
    rw [← r242_half_sq]
    calc _ = ((eps (K := QStar) (Word.depth ρ)*((r242HalfQ*r242HalfQ)*r246CLam (Word.depth π4)+𝟙))*r244Lambda b)+
          ((eps (K := QStar) (Word.depth ρ)*r244Lambda b)*((omegaHaarWitnessBinaryAmplitude x*omegaHaarWitnessBinaryAmplitude x)+(-𝟙))) :=
          polyCheck_sound (ρ := lookup [r242HalfQ,eps (K := QStar) (Word.depth ρ),r246CLam (Word.depth π4),
            r244Lambda b,omegaHaarWitnessBinaryAmplitude x]) r246C_cert_eig
      _ = _ := by rw [r246C_amp_sq,add_neg_cancel,mul_zero,add_zero]

/-- **Eigenpaar.** `A η_π = (Λ_{|π|} λ₁) η_π`. -/
theorem r246C_eta_eigen (o : OmegaNode TreeN.zero) (b : TreeN) (π : R246BinaryWord) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩ (r246CEta o π) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r246CLam (Word.depth π)*r244Lambda b)) (r246CEta o π) := by
  have h := r246C_eta_action_gen o b π []
  change omegaHaarAngle o _ _ (r246CEta o π) =
    omegaHaarCompletion_scale o (TreeR.ofQ ((eps (K := QStar) TreeN.zero*r246CLam (Word.depth π))*r244Lambda b)) (r246CEta o π) at h
  rw [eps_zero,one_mul] at h
  exact h

/-! ## Geschlossene Form von Λ_k -/

-- q·Λ+1 unter 3Λ = 4(1−E)
private theorem r246C_cert_lam : polyCheck
    (((PE.one+PE.one)+PE.one)*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))+PE.one))
    ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(((PE.one+PE.one)+PE.one)*(PE.var (TreeN.succ TreeN.zero))))+((PE.one+PE.one)+PE.one)) = true := by
  decide +kernel

-- h, E: q·4(1−E)+3 = 4(1−qE) + ((h+h)(h+h) − 1)
private theorem r246C_cert_lam2 : polyCheck
    ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(((PE.one+PE.one)+(PE.one+PE.one))*(PE.one+(-(PE.var (TreeN.succ TreeN.zero))))))+((PE.one+PE.one)+PE.one))
    ((((PE.one+PE.one)+(PE.one+PE.one))*(PE.one+(-(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))))+
      ((((PE.var TreeN.zero)+(PE.var TreeN.zero))*((PE.var TreeN.zero)+(PE.var TreeN.zero)))+(-PE.one))) = true := by
  decide +kernel

private theorem r246C_cert_sq4 : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel

/-- `3·Λ_k = 4·(1 − 4^{−k})`; also `λ_k = Λ_k λ₁ = (4/3)(1−4^{−k}) λ₁ = (q−2)/(3(q−1))·(1−4^{−k})`. -/
theorem r246C_lam_closed (k : TreeN) :
    (𝟙+𝟙+𝟙)*r246CLam k = ((𝟙+𝟙)+(𝟙+𝟙))*(𝟙 + -(eps (K := QStar) k*eps k)) := by
  induction k with
  | nil =>
    change (𝟙+𝟙+𝟙)*(𝟘 : QStar) = ((𝟙+𝟙)+(𝟙+𝟙))*(𝟙 + -(eps (K := QStar) TreeN.zero*eps TreeN.zero))
    rw [eps_zero,mul_one,add_neg_cancel,mul_zero,mul_zero]
  | cons u k ih =>
    cases u
    change (𝟙+𝟙+𝟙)*(r242QuarterQ*r246CLam k + 𝟙) = ((𝟙+𝟙)+(𝟙+𝟙))*(𝟙 + -(eps (K := QStar) (TreeN.succ k)*eps (TreeN.succ k)))
    rw [r242_eps_succ,← r242_half_sq]
    calc (𝟙+𝟙+𝟙)*((r242HalfQ*r242HalfQ)*r246CLam k + 𝟙)
        = (r242HalfQ*r242HalfQ)*((𝟙+𝟙+𝟙)*r246CLam k)+(𝟙+𝟙+𝟙) :=
          polyCheck_sound (ρ := lookup [r242HalfQ,r246CLam k]) r246C_cert_lam
      _ = (r242HalfQ*r242HalfQ)*(((𝟙+𝟙)+(𝟙+𝟙))*(𝟙 + -(eps (K := QStar) k*eps k)))+(𝟙+𝟙+𝟙) := by rw [ih]
      _ = (((𝟙+𝟙)+(𝟙+𝟙))*(𝟙 + -((r242HalfQ*r242HalfQ)*(eps (K := QStar) k*eps k))))+
            (((r242HalfQ+r242HalfQ)*(r242HalfQ+r242HalfQ))+(-𝟙)) :=
          polyCheck_sound (ρ := lookup [r242HalfQ,eps (K := QStar) k*eps k]) r246C_cert_lam2
      _ = _ := by
          have hsq : (r242HalfQ*r242HalfQ)*(eps (K := QStar) k*eps k) = (r242HalfQ*eps (K := QStar) k)*(r242HalfQ*eps k) :=
            polyCheck_sound (ρ := lookup [r242HalfQ,eps (K := QStar) k]) r246C_cert_sq4
          rw [r242_half_twice,mul_one,add_neg_cancel,add_zero,hsq]

end LocalStar.Rootless

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! ## Rang eins auf dem Ahnenraum -/

/-- `A U_w = λ₁ E(U_w, η_π) · η_π`: auf dem Ahnenraum wirkt `A` als Rang-eins-Operator. -/
theorem r246C_ancestor_rank_one (o : OmegaNode TreeN.zero) (s : R246BinaryWord) (c : Child (TreeN.succ TreeN.one))
    (w : R246BinaryWord) (b : TreeN) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) w),TreeN.succ b⟩
        (r246CU o w) =
      omegaHaarCompletion_scale o
        (omegaHaarCompletion_pair o (r246CU o w) (r246CEta o (appL (appL s [c]) w))*TreeR.ofQ (r244Lambda b))
        (r246CEta o (appL (appL s [c]) w)) := by
  rw [r246C_ancestor_action,omegaHaarCompletion_pair_comm,r246C_eta_pair_U]

/-! ## Blockwirkung -/

theorem r246C_block_below_Qfixed (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) (u : R246BinaryWord)
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩ (r246CV o (appL u π) A) =
      r246CV o (appL u π) A := by
  apply r228_block_fixed_in_ancestor o (omegaHaarWitnessBinaryIndex o) _ (appL u π) A hA
  refine ⟨TreeN.zero_le _,(omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨r228QWord b u,?_⟩⟩
  rw [r242_q_word_node]
  exact (omegaSelectedWordNode_appL TreeN.zero o u π).symm

theorem r246C_block_disjoint_zero (o : OmegaNode TreeN.zero) (π : R246BinaryWord) (b : TreeN) (wb : R246BinaryWord)
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘)
    (hd : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) v) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩ (r246CV o wb A) =
      omegaHaarCompletion_zero o := by
  have hz := omegaHaarCompletion_reminimize_disjoint_zero o ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩
    (omegaHaarWitnessBinaryIndex (omegaSelectedWordNode TreeN.zero o wb)) (r246CV o wb A) (by
      intro e
      letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o wb) e.1
      by_cases he : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) e.1
      · left
        intro n hn
        exact hd e.1 (r227_cut_parent_in_cone _ _ _ e hn) he
      · right
        intro n hn
        exact he (r227_cut_parent_in_cone _ _ _ e hn))
  rw [r246C_block_fixed_self o wb A hA] at hz
  exact hz

private theorem r246C_cert_poly : polyCheck
    ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))+
      (((-(PE.one+(PE.var (TreeN.succ TreeN.zero))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+
        ((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))))
    PE.zero = true := by decide +kernel

/-- Ein Vektor, den `A` auf ein Vielfaches einer `L`-Eigenmode abbildet, erfüllt das kubische Polynom. -/
theorem r246C_poly_of_action (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (L x : TreeR QStar)
    (X E : R174Vector p) (h : omegaHaarAngle p a d X = omegaHaarCompletion_scale p x E)
    (heig : omegaHaarAngle p a d E = omegaHaarCompletion_scale p L E) :
    r228AnglePoly p a d L X = omegaHaarCompletion_zero p := by
  have h2 : omegaHaarAngle p a d (omegaHaarAngle p a d X) = omegaHaarCompletion_scale p (x*L) E := by
    rw [h,r227_angle_scale,heig,omegaHaarCompletion_scale_mul]
  have h3 : omegaHaarAngle p a d (omegaHaarAngle p a d (omegaHaarAngle p a d X)) =
      omegaHaarCompletion_scale p ((x*L)*L) E := by
    rw [h2,r227_angle_scale,heig,omegaHaarCompletion_scale_mul]
  unfold r228AnglePoly
  dsimp only
  have hs : (x*L)*L + ((-(𝟙+L))*(x*L) + L*x) = 𝟘 := polyCheck_sound (ρ := lookup [x,L]) r246C_cert_poly
  rw [h3,h2,h,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← omegaHaarCompletion_scale_add_scalar,← omegaHaarCompletion_scale_add_scalar,hs,omegaHaarCompletion_scale_zero]

/-- Jeder balancierte binäre Haar-Block erfüllt `A(A−I)(A−λ_k)=0`. -/
theorem r246C_block_poly (o : OmegaNode TreeN.zero) (s0 : R246BinaryWord) (c0 : Child (TreeN.succ TreeN.one))
    (w0 : R246BinaryWord) (b : TreeN) (wb : R246BinaryWord) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b)) (r246CV o wb A) =
      omegaHaarCompletion_zero o := by
  have hP := r228_block_fixed o (omegaHaarWitnessBinaryIndex o) wb A
  rcases r246C_trichotomy o (appL (appL s0 [c0]) w0) wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · apply r228_anglePoly_onOneMode
    refine ⟨hP,?_⟩
    unfold omegaHaarAngle
    rw [hP,hu,r246C_block_below_Qfixed o _ b u A hA,← hu,hP,omegaHaarCompletion_scale_one]
  · rw [hs]
    apply r246C_poly_of_action o _ _ _ (TreeR.ofQ (A TreeN.zero)*(TreeR.ofQ (r246Scale c s)*TreeR.ofQ (r244Lambda b)))
      _ (r246CEta o (appL (appL s [c]) wb))
    · rw [r246C_root_scale o wb A hA,r227_angle_scale,r246C_ancestor_action,omegaHaarCompletion_scale_mul]
    · exact r246C_eta_eigen o b _
  · apply r228_anglePoly_onZeroMode
    refine ⟨hP,?_⟩
    unfold omegaHaarAngle
    rw [hP,r246C_block_disjoint_zero o _ b wb A hA hd,
      omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

theorem r246C_blockSum_poly (o : OmegaNode TreeN.zero) (s0 : R246BinaryWord) (c0 : Child (TreeN.succ TreeN.one))
    (w0 : R246BinaryWord) (b : TreeN)
    (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ TreeN.one))))
    (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b))
      (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced TreeN.zero A L)) = omegaHaarCompletion_zero o := by
  induction L with
  | nil =>
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) _ _) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
    exact r228_anglePoly_zero o _ _ _
  | cons u L ih =>
    let a := omegaHaarWitnessBinaryIndex o
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) _ _) (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
    rw [r228_anglePoly_add]
    change omegaHaarCompletion_add o
      (r228AnglePoly o _ _ _ (r228Block o a u (A u)))
      (r228AnglePoly o _ _ _ (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L))) = _
    rw [r246C_block_poly o s0 c0 w0 b u (A u) (hA u (Or.inl rfl)),omegaHaarCompletion_zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r246C_finite_poly (o : OmegaNode TreeN.zero) (s0 : R246BinaryWord) (c0 : Child (TreeN.succ TreeN.one))
    (w0 : R246BinaryWord) (b : TreeN) (f : FinPot (TreeN.succ TreeN.one)) (hf : OmegaHaarFiniteBalanced f) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b))
      (r228Finite o (omegaHaarWitnessBinaryIndex o) f hf) = omegaHaarCompletion_zero o := by
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) _ _)
      (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) _ _) (r228_finite_add o a c g hc hg)).trans ?_
  refine (r228_anglePoly_add o _ _ _ _ _).trans ?_
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have h1 : r228AnglePoly o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b)) (r228Finite o a c hc) = omegaHaarCompletion_zero o :=
    (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) _ _) hzero).trans (r228_anglePoly_zero o _ _ _)
  have h2 := r246C_blockSum_poly o s0 c0 w0 b A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)
  rw [h1,omegaHaarCompletion_zero_add]
  exact h2

/-- **Globales kubisches Polynom** für beliebige relative Tiefe: `A(A−I)(A−λ_k I) = 0` auf dem ganzen Träger,
`λ_k = Λ_k λ₁`. -/
theorem r246C_annihilating_polynomial (o : OmegaNode TreeN.zero) (s0 : R246BinaryWord) (c0 : Child (TreeN.succ TreeN.one))
    (w0 : R246BinaryWord) (b : TreeN) (U : R174Vector o) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b)) U = omegaHaarCompletion_zero o :=
  r228_anglePoly_of_finite o (omegaHaarWitnessBinaryIndex o)
    ⟨omegaSelectedWordNode TreeN.zero o (appL (appL s0 [c0]) w0),TreeN.succ b⟩
    (TreeR.ofQ (r246CLam (Word.depth (appL (appL s0 [c0]) w0))*r244Lambda b)) (r246C_finite_poly o s0 c0 w0 b) U

/-- `η_π` ist eine Winkeleigenmode mit `λ_k = Λ_k λ₁`. -/
theorem r246C_eta_angleMode (o : OmegaNode TreeN.zero) (b : TreeN) (π : R246BinaryWord) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) ⟨omegaSelectedWordNode TreeN.zero o π,TreeN.succ b⟩
      (TreeR.ofQ (r246CLam (Word.depth π)*r244Lambda b)) (r246CEta o π) :=
  ⟨r246C_eta_fixed o π,r246C_eta_eigen o b π⟩

end LocalStar.Rootless

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

-- h, L, a
private theorem r246C_cert_norm : polyCheck
    (((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*PE.zero)))+
      ((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*PE.zero)+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*PE.one))))
    ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))+PE.one)+
      (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-PE.one))) = true := by
  decide +kernel

/-- Norm des Ahnenvektors: `E(η_π, η_π) = Λ_{|π|}` (Normierung des mittleren Projektors). -/
theorem r246C_eta_norm (o : OmegaNode TreeN.zero) (π : R246BinaryWord) :
    omegaHaarCompletion_pair o (r246CEta o π) (r246CEta o π) = TreeR.ofQ (r246CLam (Word.depth π)) := by
  induction π with
  | nil =>
    change omegaHaarCompletion_pair o (omegaHaarCompletion_zero o) (omegaHaarCompletion_zero o) = TreeR.ofQ 𝟘
    rw [omegaHaarCompletion_pair_zero_left,TreeR.ofQ_zero]
  | cons x π ih =>
    have hηU : omegaHaarCompletion_pair o (r246CEta o π) (r246CU o π) = 𝟘 := by
      rw [← r246C_block_witness]
      exact r246C_eta_pair_off o π π r246CWitAmp r246C_witAmp_balanced (r246C_not_self_anc π)
    have hUη : omegaHaarCompletion_pair o (r246CU o π) (r246CEta o π) = 𝟘 := by
      rw [omegaHaarCompletion_pair_comm,hηU]
    rw [r246C_eta_cons]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    rw [ih,hηU,hUη,r246_ancestor_unit]
    change _ = TreeR.ofQ (r242QuarterQ*r246CLam (Word.depth π)+𝟙)
    rw [← r242_half_sq,TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_mul r242HalfQ r242HalfQ,TreeR.ofQ_one]
    calc _ = (((TreeR.ofQ r242HalfQ*TreeR.ofQ r242HalfQ)*TreeR.ofQ (r246CLam (Word.depth π)))+𝟙)+
          ((TreeR.ofQ (omegaHaarWitnessBinaryAmplitude x)*TreeR.ofQ (omegaHaarWitnessBinaryAmplitude x))+(-𝟙)) :=
          polyCheck_sound (ρ := lookup [TreeR.ofQ r242HalfQ,TreeR.ofQ (r246CLam (Word.depth π)),
            TreeR.ofQ (omegaHaarWitnessBinaryAmplitude x)]) r246C_cert_norm
      _ = _ := by
          rw [← TreeR.ofQ_mul (omegaHaarWitnessBinaryAmplitude x) (omegaHaarWitnessBinaryAmplitude x),r246C_amp_sq,
            TreeR.ofQ_one,add_neg_cancel,add_zero]

end LocalStar.Rootless
