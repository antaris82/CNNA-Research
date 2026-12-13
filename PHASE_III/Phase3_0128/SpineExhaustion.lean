import Phase3_0126.WanderingWindowBound
import Phase3_0122.SideLayerModulus

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o
local notation "E" => omegaHaarCompletion_energy o
local notation "Z" => omegaHaarCompletion_zero o
local notation "W" => p3ebIncrement o

theorem p3ef_label_omitted (a : OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ TreeN.PathLT e.2 (r248Arity a.b)) (n : TreeN) :
    ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n) := by
  intro h
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero a.root (r248Arity a.b) n e h
  have hh : e.2 = c.idx := congrArg Prod.snd hw
  apply he
  rw [hh]
  exact c.lt

theorem p3ef_fixed_arity_dark (b : TreeN) (v : OmegaNode TreeN.zero) (z : TreeZ) :
    P ⟨.spine z,b⟩ (r163EdgeUnit o (v,r248Arity b)) = Z := by
  apply p3dr_omitted_edge_unit
  intro n
  exact p3ef_label_omitted _ _ (TreeN.lt_irrefl _) n

theorem p3ef_fixed_arity_window_dark (b : TreeN) (v : OmegaNode TreeN.zero) (z t : TreeZ) :
    W ⟨.spine z,b⟩ ⟨.spine t,b⟩ (r163EdgeUnit o (v,r248Arity b)) = Z := by
  unfold p3ebIncrement
  rw [p3ef_fixed_arity_dark o b v t,p3ef_fixed_arity_dark o b v z]
  exact (omegaHaarCompletion_difference_zero_iff o Z Z).2 rfl

theorem p3ef_spine_past_omitted (z : TreeZ) (b : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ TreeZ.LE z (omegaBase e.1)) (n : TreeN) :
    ¬ InL e (omegaSectorEdgeCut TreeN.zero (.spine z) (r248Arity b) n) := by
  intro h
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp
    (r251_edge_source_reach ⟨.spine z,b⟩ e n h)
  change omegaDescend TreeN.zero (.spine z) (ArityEmbedding.wordOmega w) = e.1 at hw
  have hb := omegaBase_descend_mono (.spine z) (ArityEmbedding.wordOmega w)
  rw [hw] at hb
  exact he hb

theorem p3ef_spine_past_packet_zero (z : TreeZ) (b : TreeN) (F : List (OmegaOrientedEdge TreeN.zero))
    (c : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (he : ∀ e, InL e F → ¬ TreeZ.LE z (omegaBase e.1)) :
    P ⟨.spine z,b⟩ (r164EdgeSum o F c) = Z := by
  induction F with
  | nil => exact omegaHaarCompletion_reminimize_zero o _
  | cons e F ih =>
    change P ⟨.spine z,b⟩ (omegaHaarCompletion_add o
      (omegaHaarCompletion_scale o (c e) (r163EdgeUnit o e)) (r164EdgeSum o F c)) = Z
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      p3dr_omitted_edge_unit o _ e (p3ef_spine_past_omitted z b e (he e (Or.inl rfl))),
      ih (fun f hf => he f (Or.inr hf)),omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_add_zero]

theorem p3ef_spine_past_energy_bound (z : TreeZ) (b : TreeN) (F : List (OmegaOrientedEdge TreeN.zero))
    (x : H) (he : ∀ e, InL e F → ¬ TreeZ.LE z (omegaBase e.1)) :
    E (P ⟨.spine z,b⟩ x) ≤ r73HaarSqDist o x (r164EdgeProjection o F x) := by
  have hz : P ⟨.spine z,b⟩ (r164EdgeProjection o F x) = Z :=
    p3ef_spine_past_packet_zero o z b F (r164EdgeCoord o x) he
  have h := p3b_projection_contraction o (P ⟨.spine z,b⟩)
    (omegaHaarCompletion_reminimize_selfAdjoint o _) (omegaHaarCompletion_reminimize_idem o _)
    (D x (r164EdgeProjection o F x))
  rw [omegaHaarCompletion_reminimize_difference,hz] at h
  have hd : D (P ⟨.spine z,b⟩ x) Z = P ⟨.spine z,b⟩ x := by
    apply omegaHaarCompletion_pair_ext o
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [hd] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ef_label_omitted
#print axioms LocalStar.Rootless.p3ef_fixed_arity_dark
#print axioms LocalStar.Rootless.p3ef_fixed_arity_window_dark
#print axioms LocalStar.Rootless.p3ef_spine_past_omitted
#print axioms LocalStar.Rootless.p3ef_spine_past_packet_zero
#print axioms LocalStar.Rootless.p3ef_spine_past_energy_bound
