import Phase3_0130.ArityCofinality
import Phase3_0128.SpineExhaustion

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3dotIn (n : TreeN) : OmegaHaarAnchorIndex := p3dotSpineAnchor (TreeZ.ofN n) n

private theorem p3dot_le_pos (z : TreeZ) : TreeZ.LE z (TreeZ.ofN z.pos) := by
  unfold TreeZ.LE
  have he : z = TreeZ.ofN z.pos + -TreeZ.ofN z.neg :=
    (TreeZ.mkZ_self z).symm.trans (TreeZ.mkZ_eq_sub z.pos z.neg)
  rw [congrArg (fun x => TreeZ.ofN z.pos + -x) he,neg_add,neg_neg,← TreeZ.add_assoc',
    add_neg_cancel,zero_add]
  exact TreeZ.nonNeg_ofN _

private theorem p3dot_lt_thresh (z : TreeZ) (m : TreeN)
    (h : TreeN.PathLE (TreeN.succ z.pos) m) : ¬ TreeZ.LE (TreeZ.ofN m) z := by
  intro hd
  have hm := TreeZ.ofN_injective
    (TreeZ.le_antisymm (TreeZ.le_trans hd (p3dot_le_pos z))
      (TreeZ.ofN_le_ofN (TreeN.le_trans (TreeN.le_succ _) h)))
  rw [hm] at h
  exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) h)

theorem p3dot_finite_packet_past (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ n, ∀ m, TreeN.PathLE n m →
      ∀ e, InL e F → ¬ TreeZ.LE (TreeZ.ofN m) (omegaBase e.1) := by
  induction F with
  | nil => exact ⟨TreeN.zero,fun _ _ _ h => h.elim⟩
  | cons e F ih =>
    obtain ⟨n,hn⟩ := ih
    let k := TreeN.maxN (TreeN.succ (omegaBase e.1).pos) n
    refine ⟨k,fun m hm f hf => ?_⟩
    cases hf with
    | inl he =>
      rw [he]
      exact p3dot_lt_thresh _ m (TreeN.le_trans (TreeN.le_maxN_left _ _) hm)
    | inr ht => exact hn m (TreeN.le_trans (TreeN.le_maxN_right _ _) hm) f ht

theorem p3dot_window_anchor_order (n : TreeN) : OmegaHaarAnchorLE (p3dotIn n) (p3dotOut n) := by
  apply p3dot_spine_order
  unfold TreeZ.LE
  rw [neg_neg,← TreeZ.ofN_add]
  exact TreeZ.nonNeg_ofN _

theorem p3dot_diagonal_window_bound (o : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (x : OmegaHaarNamedEnergyCompletion o) (k : TreeN) :
    ∃ n, ∀ m, TreeN.PathLE n m →
      omegaHaarCompletion_energy o
        (omegaHaarCompletion_difference o x (p3ebIncrement o (p3dotIn m) (p3dotOut m) x)) ≤
      r73HaarSqDist o x (r164EdgeProjection o F x) + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨n,hn⟩ := p3dot_finite_packet_past F
  obtain ⟨d,hd⟩ := p3dot_out_energy_modulus o x k
  refine ⟨TreeN.maxN n d,fun m hm => ?_⟩
  have ha := hn m (TreeN.le_trans (TreeN.le_maxN_left _ _) hm)
  have he := hd m (TreeN.le_trans (TreeN.le_maxN_right _ _) hm)
  rw [p3ed_window_error o _ _ (p3dot_window_anchor_order m)]
  exact TreeR.add_le_add (p3ef_spine_past_energy_bound o (TreeZ.ofN m) m F x ha) he

theorem p3dot_finite_edge_approx (o : OmegaNode TreeN.zero)
    (x : OmegaHaarNamedEnergyCompletion o) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      r73HaarSqDist o x (r164EdgeProjection o F x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let U := (omegaHaarNamedEnergyCompletion_pinned o x).potential
  obtain ⟨F,hF,h⟩ := omegaHaarCompletion_tailTight o x k
  refine ⟨F,hF,?_⟩
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact o _).2
  intro t ht
  obtain ⟨G,hG,rfl⟩ := ht
  have he : omegaRealEnergyOn
      (omegaHaarNamedEnergyCompletion_pinned o
        (omegaHaarCompletion_difference o x (r164EdgeProjection o F x))).potential G =
        SComplex.sumRL G (omegaRealPrimitiveExteriorCost U F) := by
    unfold omegaRealEnergyOn
    apply SComplex.sumRL_congr
    intro e _
    unfold omegaRealEdgeCost omegaRealPrimitiveExteriorCost
    rw [omegaHaarCompletion_difference_pinned,omegaRealEdgeDrop_sub,
      ← r164EdgeCoord_drop,← r164EdgeCoord_drop]
    cases hm : memB e F with
    | true =>
      rw [show r164EdgeCoord o (r164EdgeProjection o F x) e =
        r164EdgeCoord o x e from r164EdgeSum_coord_in o F hF _ e ((memB_iff e F).mp hm),
        add_neg_cancel,zero_mul]
      rfl
    | false =>
      rw [show r164EdgeCoord o (r164EdgeProjection o F x) e = 𝟘 from
          r164EdgeSum_coord_out o F hF _ e ((memB_false_iff e F).mp hm),
        neg_zero,add_zero]
      simp only [Bool.false_eq_true,ite_false,omegaRealEdgeCost,U,r164EdgeCoord_drop]
  rw [he]
  exact h G hG

theorem p3dot_diagonal_response_exhaustion (o : OmegaNode TreeN.zero)
    (x : OmegaHaarNamedEnergyCompletion o) (k : TreeN) :
    ∃ n, ∀ m, TreeN.PathLE n m →
      omegaHaarCompletion_energy o
        (omegaHaarCompletion_difference o x (p3ebIncrement o (p3dotIn m) (p3dotOut m) x)) ≤
      TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨F,_,hF⟩ := p3dot_finite_edge_approx o x k
  obtain ⟨n,hn⟩ := p3dot_diagonal_window_bound o F x k
  exact ⟨n,fun m hm => TreeR.le_trans (hn m hm) (TreeR.add_le_add hF (TreeR.le_refl _))⟩


end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_finite_packet_past
#print axioms LocalStar.Rootless.p3dot_window_anchor_order
#print axioms LocalStar.Rootless.p3dot_diagonal_window_bound
#print axioms LocalStar.Rootless.p3dot_finite_edge_approx
#print axioms LocalStar.Rootless.p3dot_diagonal_response_exhaustion
