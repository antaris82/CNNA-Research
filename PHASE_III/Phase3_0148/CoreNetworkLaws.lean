import Phase3_0148.ResponseCoreResolution
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_rebase
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero
local notation "C" => p3netNodeCore
local notation "F" => omegaHaarCompletion_reflection

theorem p3nc_core_rebase (p q u : N) (b : TreeN) (x : H p)
    (hx : C p u b x = x) : C q u b (J p q x) = J p q x := by
  obtain ⟨hp,hc⟩ := (p3net_node_core_iff p u b x).mp hx
  apply (p3net_node_core_iff q u b _).mpr
  refine ⟨?_,?_⟩
  · rw [← omegaHaarCompletion_reminimize_rebase,hp]
  · intro c
    rw [← omegaHaarCompletion_reminimize_rebase,hc c,r252_rebase_zero]

theorem p3nc_core_two_stages_any_pin (p u : N) (b f : TreeN) (h : TreeN.PathLT b f)
    (x : H p) (hb : C p u b x = x) (hf : C p u f x = x) : x = Z p := by
  have hz := p3ncr_root_core_two_stages_disjoint u b f h (J p u x)
    (p3nc_core_rebase p u u b x hb) (p3nc_core_rebase p u u f x hf)
  have he := congrArg (J u p) hz
  rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,r252_rebase_zero] at he
  exact he

theorem p3nc_core_larger_children_not_all_dark (p u : N) (b f : TreeN) (h : TreeN.PathLT b f)
    (x : H p) (hx : C p u b x = x) (hne : x ≠ Z p) :
    ¬ (∀ c : Child (r248Arity f), P p (A (S u c.idx) f) x = Z p) := by
  intro hd
  have hp := ((p3net_node_core_iff p u b x).mp hx).1
  have hle : OmegaHaarAnchorLE (A u b) (A u f) := ⟨TreeN.le_of_lt h,.origin⟩
  have hf : P p (A u f) x = x := by
    calc
      P p (A u f) x = P p (A u f) (P p (A u b) x) := congrArg (P p (A u f)) hp.symm
      _ = P p (A u b) x := omegaHaarCompletion_reminimize_nested_up p _ _ hle x
      _ = x := hp
  exact hne (p3nc_core_two_stages_any_pin p u b f h x hx
    ((p3net_node_core_iff p u f x).mpr ⟨hf,hd⟩))

theorem p3nc_core_stage_projection (p u v : N) (b : TreeN) (x : H p)
    (hx : C p u b x = x) : C p u b (P p (A v b) x) = P p (A v b) x := by
  obtain ⟨hp,hc⟩ := (p3net_node_core_iff p u b x).mp hx
  apply (p3net_node_core_iff p u b _).mpr
  refine ⟨?_,?_⟩
  · rw [p3net_stage_sectors_commute p u v b x,hp]
  · intro c
    rw [p3net_stage_sectors_commute p (S u c.idx) v b x,hc c,omegaHaarCompletion_reminimize_zero]

theorem p3nc_projection_reflection_commute (p u v : N) (b : TreeN) (x : H p) :
    P p (A u b) (F p (A v b) x) = F p (A v b) (P p (A u b) x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    p3net_stage_sectors_commute p u v b x]

theorem p3nc_reflection_zero (p u : N) (b : TreeN) : F p (A u b) (Z p) = Z p := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zeroVector]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem p3nc_core_stage_reflection (p u v : N) (b : TreeN) (x : H p)
    (hx : C p u b x = x) : C p u b (F p (A v b) x) = F p (A v b) x := by
  obtain ⟨hp,hc⟩ := (p3net_node_core_iff p u b x).mp hx
  apply (p3net_node_core_iff p u b _).mpr
  refine ⟨?_,?_⟩
  · rw [p3nc_projection_reflection_commute p u v b x,hp]
  · intro c
    rw [p3nc_projection_reflection_commute p (S u c.idx) v b x,hc c,p3nc_reflection_zero]

def p3ncStageWord (p : N) (b : TreeN) : List N → H p → H p
  | [], x => x
  | v::w, x => F p (A v b) (p3ncStageWord p b w x)

theorem p3nc_core_stage_word (p u : N) (b : TreeN) (w : List N) (x : H p)
    (hx : C p u b x = x) : C p u b (p3ncStageWord p b w x) = p3ncStageWord p b w x := by
  induction w with
  | nil => exact hx
  | cons v w ih =>
    exact p3nc_core_stage_reflection p u v b _ ih

theorem p3nc_stage_word_energy (p : N) (b : TreeN) (w : List N) (x : H p) :
    omegaHaarCompletion_energy p (p3ncStageWord p b w x) = omegaHaarCompletion_energy p x := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change omegaHaarCompletion_energy p (F p (A v b) (p3ncStageWord p b w x)) = _
    rw [omegaHaarCompletion_reflection_energy,ih]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3nc_core_rebase
#print axioms LocalStar.Rootless.p3nc_core_two_stages_any_pin
#print axioms LocalStar.Rootless.p3nc_core_larger_children_not_all_dark
#print axioms LocalStar.Rootless.p3nc_core_stage_projection
#print axioms LocalStar.Rootless.p3nc_projection_reflection_commute
#print axioms LocalStar.Rootless.p3nc_reflection_zero
#print axioms LocalStar.Rootless.p3nc_core_stage_reflection
#print axioms LocalStar.Rootless.p3nc_core_stage_word
#print axioms LocalStar.Rootless.p3nc_stage_word_energy
