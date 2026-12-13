import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity
import Rootless_Global.G30ConfluentSearch
import Rootless_Global.G34ConfluentTranslationCovariance
import Phase3_0119.SelectionGeometry

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk

def p3goAbsorbs (p : N) (b : TreeN) (u v : N) : Prop :=
  ∀ x : H p, P p (A u b) (P p (A v b) x) = P p (A v b) x

theorem p3go_absorbs_iff_selected (p : N) (b : TreeN) (u v : N) :
    p3goAbsorbs p b u v ↔ OmegaSelectedWordReach TreeN.zero u (r248Arity b) v := by
  constructor
  · intro h
    rcases r251_reach_or_not u v (r248Arity b) with hUV | hUV
    · exact hUV
    · rcases r251_reach_or_not v u (r248Arity b) with hVU | hVU
      · obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp hVU
        cases w with
        | nil =>
          change v = u at hw
          rw [hw]
          exact .origin
        | cons a w =>
          have hd : omegaDescend TreeN.zero v (a.idx :: ArityEmbedding.wordOmega w) = u := hw
          obtain ⟨x,hx,hz,hn⟩ := r252C_deep_sep p (A v b) (A u b) _ _ hd
          have he := h x
          rw [hx,hz] at he
          exact (hn he.symm).elim
      · obtain ⟨x,hx,hn⟩ := r252C_image_vector p (A v b)
        have hd := omegaHaarCompletion_reminimize_disjoint_zero p (A u b) (A v b) x
          (r251_disjoint_of_no_reach (A u b) (A v b) hUV hVU)
        have he := h x
        rw [hd,hx] at he
        exact (hn he.symm).elim
  · intro h x
    exact omegaHaarCompletion_reminimize_nested_up p (A v b) (A u b) ⟨TreeN.le_refl _,h⟩ x

theorem p3go_selected_enlarge (u v : N) (p q : TreeN) (hPQ : TreeN.PathLE p q)
    (h : OmegaSelectedWordReach TreeN.zero u p v) :
    OmegaSelectedWordReach TreeN.zero u q v := by
  induction h with
  | origin => exact .origin
  | next v _ a ih => exact .next v ih ⟨a.idx,TreeN.lt_of_lt_of_le a.lt hPQ⟩

def p3goWordStage : Word TreeN → TreeN
  | [] => TreeN.zero
  | c::w => p3goWordStage w + c

theorem p3go_word_stage (u : N) (w : Word TreeN) :
    OmegaSelectedWordReach TreeN.zero u (r248Arity (p3goWordStage w)) (omegaDescend TreeN.zero u w) := by
  induction w with
  | nil => exact .origin
  | cons c w ih =>
    let b := p3goWordStage w
    let d := b+c
    have hbd : TreeN.PathLE (r248Arity b) (r248Arity d) :=
      TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.le_add b c))
    have hcd : TreeN.PathLT c (r248Arity d) :=
      TreeN.lt_succ_of_le (TreeN.le_trans (TreeN.le_add_left c b) (TreeN.le_succ d))
    exact .next _ (p3go_selected_enlarge u _ _ _ hbd ih) ⟨c,hcd⟩

theorem p3go_cone_stage (u v : N) (h : OmegaInCone TreeN.zero u v) :
    ∃ b, OmegaSelectedWordReach TreeN.zero u (r248Arity b) v := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨p3goWordStage w,p3go_word_stage u w⟩

def p3goResponseCone (p : N) (u v : N) : Prop := ∃ b, p3goAbsorbs p b u v

theorem p3go_response_cone_iff (p u v : N) :
    p3goResponseCone p u v ↔ OmegaInCone TreeN.zero u v := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp
      ((p3go_absorbs_iff_selected p b u v).mp h)
    exact ⟨ArityEmbedding.wordOmega w,hw⟩
  · intro h
    obtain ⟨b,hb⟩ := p3go_cone_stage u v h
    exact ⟨b,(p3go_absorbs_iff_selected p b u v).mpr hb⟩

theorem p3go_response_cone_pin_independent (p q u v : N) :
    p3goResponseCone p u v ↔ p3goResponseCone q u v :=
  (p3go_response_cone_iff p u v).trans (p3go_response_cone_iff q u v).symm

theorem p3go_response_direction (p u : N) (c : TreeN) :
    p3goResponseCone p u (omegaStep TreeN.zero u c) ∧
      ¬ p3goResponseCone p (omegaStep TreeN.zero u c) u := by
  exact ⟨(p3go_response_cone_iff _ _ _).mpr ⟨[c],rfl⟩,
    fun h => omega_not_inCone_child_parent TreeN.zero u c ((p3go_response_cone_iff _ _ _).mp h)⟩

theorem p3go_response_translation (p u v : N) (t : TreeZ) :
    p3goResponseCone p (omegaTranslate TreeN.zero t u) (omegaTranslate TreeN.zero t v) ↔
      p3goResponseCone p u v := by
  rw [p3go_response_cone_iff,p3go_response_cone_iff]
  exact omegaTranslate_cone_iff t u v

theorem p3go_edge_arity_threshold (p u : N) (b c : TreeN) :
    p3goAbsorbs p b u (omegaStep TreeN.zero u c) ↔ TreeN.PathLT c (r248Arity b) :=
  (p3go_absorbs_iff_selected _ _ _ _).trans
    (omegaSelectedWordReach_step_iff _ _ _ _ .origin c)

def p3goResponseCover (p u v : N) : Prop :=
  p3goResponseCone p u v ∧ u ≠ v ∧
  ∀ w : N, p3goResponseCone p u w → p3goResponseCone p w v → w = u ∨ w = v

theorem p3go_response_cover_parent (p u v : N) :
    p3goResponseCover p u v ↔ omegaParent TreeN.zero v = u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (p3go_response_cone_iff p u v).mp h.1
    cases w with
    | nil => exact (h.2.1 hw).elim
    | cons c w =>
      let a := omegaDescend TreeN.zero u w
      have ha : omegaStep TreeN.zero a c = v := hw
      have haa : a = u ∨ a = v :=
        h.2.2 a ((p3go_response_cone_iff p u a).mpr ⟨w,rfl⟩)
          ((p3go_response_cone_iff p a v).mpr ⟨[c],ha⟩)
      have hp : omegaParent TreeN.zero v = a := by rw [← ha,omegaParent_step]
      rcases haa with he | he
      · exact hp.trans he
      · have hb : omegaDescend TreeN.zero a [c] = a := ha.trans he.symm
        have hempty := omega_no_forward_cycle TreeN.zero a _ hb
        cases hempty
  · intro hp
    let c := omegaIncoming TreeN.zero v
    have hc : omegaStep TreeN.zero u c = v := by rw [← hp]; exact omegaStep_parent _ _
    have hn : u ≠ v := by
      intro he
      have hh : omegaDescend TreeN.zero u [c] = u := hc.trans he.symm
      have hempty := omega_no_forward_cycle TreeN.zero u _ hh
      cases hempty
    refine ⟨(p3go_response_cone_iff _ _ _).mpr ⟨[c],hc⟩,hn,?_⟩
    intro w huw hwv
    obtain ⟨s,hs⟩ := (p3go_response_cone_iff _ _ _).mp huw
    obtain ⟨t,ht⟩ := (p3go_response_cone_iff _ _ _).mp hwv
    cases s with
    | nil => exact Or.inl hs.symm
    | cons a s =>
      cases t with
      | nil => exact Or.inr ht
      | cons b t =>
        have he : omegaDescend TreeN.zero u ((b::t)++(a::s)) =
          omegaDescend TreeN.zero u [c] := by rw [r252C_descend_append,hs,ht]; exact hc.symm
        have hW := omegaDescend_word_injective TreeN.zero u _ _ he
        cases t <;> cases hW

theorem p3go_response_unique_previous (p v : N) :
    p3goResponseCover p (omegaParent TreeN.zero v) v ∧
      ∀ u, p3goResponseCover p u v → u = omegaParent TreeN.zero v :=
  ⟨(p3go_response_cover_parent _ _ _).mpr rfl,
    fun u hu => ((p3go_response_cover_parent p u v).mp hu).symm⟩

theorem p3go_shift_moves (u : N) : omegaTranslate TreeN.zero TreeZ.oneZ u ≠ u := by
  let base : N → TreeZ := fun w => match w with
    | .spine z => z
    | .side z _ _ _ => z
  intro h
  have he := congrArg base h
  have hex : base u + TreeZ.oneZ = base u := by
    cases u <;> exact he
  have h1 : TreeZ.oneZ = TreeZ.zeroZ := by
    apply CRing.add_left_cancel (a := base u)
    rw [TreeZ.add_comm' (base u) TreeZ.zeroZ,TreeZ.zero_add']
    exact hex
  exact TreeZ.zero_ne_one h1.symm

theorem p3go_no_equivariant_point : ¬ ∃ u : N, ∀ t : TreeZ, omegaTranslate TreeN.zero t u = u :=
  fun ⟨u,h⟩ => p3go_shift_moves u (h TreeZ.oneZ)

theorem p3go_label_map_descendant_identity (p : N) (f : N → N) (hf : p3selLabelMap f)
    (hforward : ∀ u, p3goResponseCone p u (f u)) : ∀ u, f u = u :=
  p3sel_forward_label_map_identity f hf (fun u => (p3go_response_cone_iff p u (f u)).mp (hforward u))

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3go_absorbs_iff_selected
#print axioms LocalStar.Rootless.p3go_selected_enlarge
#print axioms LocalStar.Rootless.p3go_word_stage
#print axioms LocalStar.Rootless.p3go_cone_stage
#print axioms LocalStar.Rootless.p3go_response_cone_iff
#print axioms LocalStar.Rootless.p3go_response_cone_pin_independent
#print axioms LocalStar.Rootless.p3go_response_direction
#print axioms LocalStar.Rootless.p3go_response_translation
#print axioms LocalStar.Rootless.p3go_edge_arity_threshold
#print axioms LocalStar.Rootless.p3go_response_cover_parent
#print axioms LocalStar.Rootless.p3go_response_unique_previous
#print axioms LocalStar.Rootless.p3go_shift_moves
#print axioms LocalStar.Rootless.p3go_no_equivariant_point
#print axioms LocalStar.Rootless.p3go_label_map_descendant_identity
