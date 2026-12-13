import Phase3_0119.SelectionTransport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "E" => omegaHaarCompletion_energy g
local notation "R" => omegaHaarCompletion_residual g
local notation "T" => p3selTransport
local notation "Z" => omegaHaarCompletion_zero g

theorem p3dz_nested_read_budget (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (x : H) :
    E (P d x) = E (P a x) + E (R a (P d x)) := by
  have he := omegaHaarCompletion_reminimize_pythagoras g a (P d x)
  rw [omegaHaarCompletion_reminimize_nested_down g a d h x] at he
  exact he

theorem p3dz_nested_read_mono (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (x : H) :
    E (P a x) ≤ E (P d x) := by
  rw [p3dz_nested_read_budget g a d h x]
  have he := TreeR.add_le_add (TreeR.le_refl (E (P a x))) (omegaHaarCompletion_energy_nonneg g (R a (P d x)))
  rw [add_zero] at he
  exact he

theorem p3dz_translate_anchor_inverse (t : TreeZ) (a : OmegaHaarAnchorIndex) :
    r237TranslateAnchor (-t) (r237TranslateAnchor t a) = a := by
  obtain ⟨v,b⟩ := a
  change (⟨omegaTranslate TreeN.zero (-t) (omegaTranslate TreeN.zero t v),b⟩ : OmegaHaarAnchorIndex) = ⟨v,b⟩
  rw [omegaTranslate_inverse]

theorem p3dz_fixed_read_transport (t : TreeZ) (a : OmegaHaarAnchorIndex) (x : H) :
    E (P a (T t g x)) = E (P (r237TranslateAnchor t a) x) := by
  have h := p3sel_transport_covariant t g (r237TranslateAnchor t a) x
  rw [p3dz_translate_anchor_inverse t a] at h
  calc
    _ = E (T t g (P (r237TranslateAnchor t a) x)) := congrArg E h.symm
    _ = _ := by
      rw [← omegaHaarCompletion_pair_self g (T t g (P (r237TranslateAnchor t a) x)),
        p3sel_transport_pair, omegaHaarCompletion_pair_self]

theorem p3dz_transport_record_budget (t : TreeZ) (a : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a (r237TranslateAnchor t a)) (x : H) :
    E (P a (T t g x)) = E (P a x) + E (R a (P (r237TranslateAnchor t a) x)) := by
  rw [p3dz_fixed_read_transport]
  exact p3dz_nested_read_budget g a _ h x

theorem p3dz_transport_record_mono (t : TreeZ) (a : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a (r237TranslateAnchor t a)) (x : H) :
    E (P a x) ≤ E (P a (T t g x)) := by
  rw [p3dz_fixed_read_transport]
  exact p3dz_nested_read_mono g a _ h x

theorem p3dz_spine_step_order (z : TreeZ) (b : TreeN) :
    OmegaHaarAnchorLE (⟨.spine (z + TreeZ.oneZ),b⟩ : OmegaHaarAnchorIndex) ⟨.spine z,b⟩ := by
  refine ⟨TreeN.le_refl _, ?_⟩
  have h := OmegaSelectedWordReach.next (.spine z)
    (OmegaSelectedWordReach.origin : OmegaSelectedWordReach TreeN.zero (.spine z) (TreeN.succ (TreeN.succ b)) (.spine z))
    (⟨TreeN.zero,TreeN.zero_lt_succ _⟩ : Child (TreeN.succ (TreeN.succ b)))
  change OmegaSelectedWordReach TreeN.zero (.spine z) _ (omegaStep TreeN.zero (.spine z) TreeN.zero) at h
  exact h

theorem p3dz_spine_monotone (z : TreeZ) (b : TreeN) (x : H) :
    E (P ⟨.spine z,b⟩ x) ≤ E (P ⟨.spine z,b⟩ (T (-TreeZ.oneZ) g x)) := by
  apply p3dz_transport_record_mono
  change OmegaHaarAnchorLE (⟨.spine z,b⟩ : OmegaHaarAnchorIndex) ⟨.spine (z + -TreeZ.oneZ),b⟩
  have h := p3dz_spine_step_order (z + -TreeZ.oneZ) b
  rw [omegaTranslate_cancel_base_left z TreeZ.oneZ] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dz_nested_read_budget
#print axioms LocalStar.Rootless.p3dz_nested_read_mono
#print axioms LocalStar.Rootless.p3dz_translate_anchor_inverse
#print axioms LocalStar.Rootless.p3dz_fixed_read_transport
#print axioms LocalStar.Rootless.p3dz_transport_record_budget
#print axioms LocalStar.Rootless.p3dz_transport_record_mono

#print axioms LocalStar.Rootless.p3dz_spine_step_order
#print axioms LocalStar.Rootless.p3dz_spine_monotone
