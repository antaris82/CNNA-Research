import Phase3_0163.ComplementInteraction
open LocalStar.Rootless
/-- Claude, check lemma for the review: the normalized commutator of the two crossed sectors is a quarter-turn on its own image plane. -/
theorem competing_response_quarter_turn (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    ∃ R : R252RankData p a d, ∀ x y : TreeR QStar,
      omegaHaarCompletion_scale p R.r (omegaHaarCompletion_commutator p a d (r252Plane R x y)) = r252Plane R (-y) x := by
  obtain ⟨R⟩ := r252_cross_rank_at p a d h
  exact ⟨R,fun x y => r252_J_plane R x y⟩
#print axioms competing_response_quarter_turn
#print axioms LocalStar.Rootless.r252_J_plane
