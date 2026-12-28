import Phase3_0163.ComplementInteraction
open LocalStar.Rootless
/-- Claude, check lemma for §6.4: J = ρ[D_r,D_q] along one path, on its exact image plane. -/
theorem e1_on_transitions (p u v : OmegaNode TreeN.zero) (b f : TreeN) (hbf : TreeN.PathLE b f)
    (hv : OmegaSelectedWordReach TreeN.zero u (r248Arity b) v) (hc : R251Cross ⟨u,b⟩ ⟨v,f⟩) :
    ∃ (rho : TreeR QStar) (plane : TreeR QStar → TreeR QStar → OmegaHaarNamedEnergyCompletion p),
      let J := fun x => omegaHaarCompletion_scale p rho (p3ogComm p ⟨u,f⟩ ⟨v,f⟩ ⟨u,b⟩ ⟨v,b⟩ x)
      (∀ y, (∃ x, p3ogComm p ⟨u,f⟩ ⟨v,f⟩ ⟨u,b⟩ ⟨v,b⟩ x = y) ↔ ∃ s t, y = plane s t) ∧
      (∀ s t s' t', plane s t = plane s' t' → s = s' ∧ t = t') ∧
      (∀ s t, J (plane s t) = plane (-t) s) ∧
      (∀ s t, J (J (plane s t)) = omegaHaarCompletion_neg p (plane s t)) := by
  obtain ⟨R⟩ := r252_cross_rank_at p _ _ hc
  refine ⟨R.r, r252Plane R, ?_, fun s t s' t' => r252_plane_injective R s t s' t', ?_, ?_⟩
  · intro y; simp only [p3og_same_path p u v b f hbf hv]; exact r252_C_image R y
  · intro s t; simp only [p3og_same_path p u v b f hbf hv]; exact r252_J_plane R s t
  · intro s t
    simp only [p3og_same_path p u v b f hbf hv]
    exact (r252_J_square R _).trans (congrArg _ (r252_support_on_plane R s t))
#print axioms e1_on_transitions
