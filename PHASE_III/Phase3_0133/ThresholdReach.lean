import Phase3_0133.SideBaseDisjoint
import Phase3_0120.BranchAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3ek_translate_side_base (t z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (b : TreeN) :
    omegaBase (r237TranslateAnchor t ⟨.side z c hc w,b⟩).root = z + t := rfl

theorem p3ek_spine_side_reach (z j : TreeZ) (b c : TreeN) (hc : c ≠ TreeN.zero) :
    OmegaSelectedWordReach TreeN.zero (.spine z) (r248Arity b) (.side j c hc []) ↔
      TreeZ.LE z j ∧ TreeN.PathLT c (r248Arity b) := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
    change omegaDescend TreeN.zero (.spine z) (ArityEmbedding.wordOmega w) = .side j c hc [] at hw
    have hb := omegaBase_descend_mono (.spine z) (ArityEmbedding.wordOmega w)
    rw [hw] at hb
    refine ⟨hb,?_⟩
    cases w with
    | nil => cases hw
    | cons d w =>
      change omegaStep TreeN.zero (omegaDescend TreeN.zero (.spine z) (ArityEmbedding.wordOmega w)) d.idx = .side j c hc [] at hw
      have he := congrArg (omegaIncoming TreeN.zero) hw
      rw [omegaIncoming_step] at he
      change d.idx = c at he
      rw [← he]
      exact d.lt
  · rintro ⟨hz,hl⟩
    have hr := (p3egHost_spine_le j z b b hz (TreeN.le_refl b)).2
    have hs := OmegaSelectedWordReach.next (.spine j) hr (⟨c,hl⟩ : Child (r248Arity b))
    change OmegaSelectedWordReach TreeN.zero (.spine z) (r248Arity b)
      (if h : c = TreeN.zero then OmegaNode.spine (j+TreeZ.oneZ) else OmegaNode.side j c h []) at hs
    rw [dite_eq_right hc] at hs
    exact hs

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g

theorem p3ek_threshold_fixed (z j : TreeZ) (b c : TreeN) (hc : c ≠ TreeN.zero)
    (hz : TreeZ.LE z j) (hl : TreeN.PathLT c (r248Arity b)) (x : H)
    (hx : P ⟨.side j c hc [],TreeN.zero⟩ x = x) : P ⟨.spine z,b⟩ x = x := by
  have h : OmegaHaarAnchorLE ⟨.side j c hc [],TreeN.zero⟩ ⟨.spine z,b⟩ :=
    ⟨TreeN.zero_le b,(p3ek_spine_side_reach z j b c hc).mpr ⟨hz,hl⟩⟩
  calc
    _ = P ⟨.spine z,b⟩ (P ⟨.side j c hc [],TreeN.zero⟩ x) := congrArg (P ⟨.spine z,b⟩) hx.symm
    _ = _ := (omegaHaarCompletion_reminimize_nested_up g _ _ h x).trans hx

theorem p3ek_threshold_zero (z j : TreeZ) (b c : TreeN) (hc : c ≠ TreeN.zero)
    (hn : ¬ (TreeZ.LE z j ∧ TreeN.PathLT c (r248Arity b))) (x : H)
    (hx : P ⟨.side j c hc [],TreeN.zero⟩ x = x) : P ⟨.spine z,b⟩ x = Z := by
  have hout : ¬ OmegaInCone TreeN.zero (.side j c hc []) (.spine z) := by
    rintro ⟨w,hw⟩
    rw [p3sel_side_descend_base] at hw
    cases hw
  cases p3dr_outside_binary_cases ⟨.side j c hc [],TreeN.zero⟩ ⟨.spine z,b⟩ rfl hout with
  | inl h => exact (hn ((p3ek_spine_side_reach z j b c hc).mp h.2)).elim
  | inr h =>
    calc
      _ = P ⟨.spine z,b⟩ (P ⟨.side j c hc [],TreeN.zero⟩ x) := congrArg (P ⟨.spine z,b⟩) hx.symm
      _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g _ _ x (fun e => (h e).symm)
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ek_translate_side_base
#print axioms LocalStar.Rootless.p3ek_spine_side_reach
#print axioms LocalStar.Rootless.p3ek_threshold_fixed
#print axioms LocalStar.Rootless.p3ek_threshold_zero
