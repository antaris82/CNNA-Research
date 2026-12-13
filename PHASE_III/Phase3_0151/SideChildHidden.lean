import Phase3_0151.SideChildCompletion

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "ip" => omegaHaarCompletion_pair

theorem p3sh_unadmitted_disjoint (u : N) (b f c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity b)) :
    R251EdgeDisjoint (A u b) (A (S u c) f) := by
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh := omegaDescend_word_injective TreeN.zero u (ArityEmbedding.wordOmega w) [c] hw
      cases w with
      | nil => cases hh
      | cons d w =>
        change d.idx :: ArityEmbedding.wordOmega w = [c] at hh
        exact hc ((List.cons.inj hh).1 ▸ d.lt)
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh : omegaDescend TreeN.zero u (appL (ArityEmbedding.wordOmega w) [c]) =
          omegaDescend TreeN.zero u [] := by
        rw [omegaDescend_appL_words]
        exact hw
      have he := omegaDescend_word_injective TreeN.zero u _ _ hh
      rw [p3wl_appL_eq_append] at he
      have he' : [c] = ([] : List TreeN) := (List.append_eq_nil_iff.mp he).2
      cases he'

theorem p3sh_dark_to_visible (p u : N) (b f c : TreeN)
    (hbf : TreeN.PathLE b f) (hc : ¬ TreeN.PathLT c (r248Arity b))
    (x : H p) (hx : P p (A u b) x = x) :
    let y := p3slCreate p u f c x
    P p (A u b) y = Z p ∧ p3slRetrieve p u f c y = x ∧ E p y = E p x := by
    have hf : P p (A u f) x = x := by
      rw [← hx, omegaHaarCompletion_reminimize_nested_up p (A u b) (A u f)
          ⟨hbf, OmegaSelectedWordReach.origin⟩]
    refine ⟨?_, ?_, ?_⟩
    · change P p (A u b) (p3slMove p u (S u c) f x) = Z p
      rw [← p3sl_move_target p u (S u c) f x]
      exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
          (p3sh_unadmitted_disjoint u b f c hc)
    · exact (p3sl_move_back p u (S u c) f x).trans hf
    · simp only [← omegaHaarCompletion_pair_self, p3slCreate, p3sl_move_pair, hf]

theorem p3sh_stage_rebase (p t u : N) (b : TreeN) (x : H p) :
    omegaHaarCompletion_sectorStage p (A u b) x =
      omegaHaarCompletion_sectorStage t (A u b) (omegaHaarCompletion_rebase p t x) := by
    have hx := omegaHaarCompletion_sectorStage_trace p (A u b) x
    have hy := omegaHaarCompletion_sectorStage_trace t (A u b) (omegaHaarCompletion_rebase p t x)
    rw [omegaHaarCompletion_rebase_pinned, omegaPinnedRealRebase_comp] at hy
    exact omegaHaarStageTrace_unique (A u b) _ _ _ hx hy

theorem p3sh_move_rebase (p t u v : N) (b : TreeN) (x : H p) :
    omegaHaarCompletion_rebase p t (p3slMove p u v b x) =
        p3slMove t u v b (omegaHaarCompletion_rebase p t x) := by
    apply omegaHaarNamedEnergyCompletion_pinned_injective t
    unfold p3slMove p3slPlace
    rw [omegaHaarCompletion_rebase_pinned, omegaHaarCompletion_includeUnion_pinned,
        omegaHaarGlobalUnion_pinned_rebase, omegaHaarCompletion_includeUnion_pinned,
        p3sh_stage_rebase p t u b x]

theorem p3sh_root_edge_residual (p u : N) (b : TreeN) (c : Child (r248Arity b)) :
    let e := r163EdgeUnit p (u,c.idx)
    E p (D p e (P p (A u b) e)) =
      𝟙 + -TreeR.ofQ ((𝟙 + -inv (r249P b)) * (𝟙 + -inv (r249P b))) := by
    let e := r163EdgeUnit p (u,c.idx)
    let q := P p (A u b) e
    have h : ip p q q = ip p e q := by
      unfold q
      rw [omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_idem]
    change E p (D p e q) = _
    rw [← omegaHaarCompletion_pair_self]
    simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p q e, h, neg_add, neg_neg,
        neg_add_cancel, add_zero]
    rw [show ip p e q = TreeR.ofQ ((𝟙 + -inv (r249P b)) *
        (𝟙 + -inv (r249P b))) by
      exact (r183RootProjectorEntry p u b c c).trans (by rw [pt_self])]
    rw [show ip p e e = 𝟙 from r163EdgeUnit_pair_self p (u,c.idx)]

def p3shRelocateName (v : N) (a : OmegaHaarNamedStage) : OmegaHaarNamedStage :=
    ⟨A v a.index.b, a.stage, a.form, a.represents⟩

theorem p3sh_move_on_name (p u v : N) (b : TreeN) (x : OmegaHaarNamedEnergyCauchy p) :
    p3slMove p u v b (omegaHaarNamedEnergy_class p x) =
        omegaHaarCompletion_includeNamed p
          (p3shRelocateName v (omegaHaarNamedReminimize p (A u b) x)) := by
    rw [r228_includeNamed_eq_union]
    rfl

theorem p3sh_move_root_edge (p u v : N) (b : TreeN) (c : Child (r248Arity b)) :
    p3slMove p u v b (r163EdgeUnit p (u,c.idx)) =
        P p (A v b) (r163EdgeUnit p (v,c.idx)) := by
    unfold p3slMove p3slPlace omegaHaarCompletion_reminimize
    rw [r183RootCut_stage, r183RootCut_stage]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sh_unadmitted_disjoint
#print axioms LocalStar.Rootless.p3sh_dark_to_visible
#print axioms LocalStar.Rootless.p3sh_stage_rebase
#print axioms LocalStar.Rootless.p3sh_move_rebase
#print axioms LocalStar.Rootless.p3sh_root_edge_residual
#print axioms LocalStar.Rootless.p3sh_move_on_name
#print axioms LocalStar.Rootless.p3sh_move_root_edge
