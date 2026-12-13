import Phase3_0128.SpineExhaustion
import Phase3_0053.FiniteDensity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3eg_arity_order (v : OmegaNode TreeN.zero) (b c : TreeN) (h : TreeN.PathLE b c) :
    OmegaHaarAnchorLE ⟨v,b⟩ ⟨v,c⟩ :=
  ⟨h,OmegaSelectedWordReach.origin⟩

theorem p3eg_spine_common (a d : OmegaHaarAnchorIndex) :
    ∃ z : TreeZ, ∃ b : TreeN, OmegaHaarAnchorLE a ⟨.spine z,b⟩ ∧ OmegaHaarAnchorLE d ⟨.spine z,b⟩ := by
  obtain ⟨z,hz⟩ := omega_finite_common_ancestor [a.root,d.root]
  obtain ⟨u,hu⟩ := hz a.root (Or.inl rfl)
  obtain ⟨v,hv⟩ := hz d.root (Or.inr (Or.inl rfl))
  let b := TreeN.maxN (TreeN.maxN a.b d.b) (TreeN.maxN (ArityEmbedding.bound u) (ArityEmbedding.bound v))
  let q := TreeN.succ (TreeN.succ b)
  let s : OmegaHaarAnchorIndex := ⟨OmegaNode.spine z,b⟩
  have hb : TreeN.PathLE b q := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self b)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ b)))
  have hbu : TreeN.PathLE (ArityEmbedding.bound u) q := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)) hb
  have hbv : TreeN.PathLE (ArityEmbedding.bound v) q := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)) hb
  let U := ArityEmbedding.liftWord q u (fun c hc => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hbu)
  let V := ArityEmbedding.liftWord q v (fun c hc => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hbv)
  refine ⟨z,b,⟨TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _),?_⟩,
    ⟨TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _),?_⟩⟩
  · apply (omegaSelectedWordReach_iff_image TreeN.zero s.root q a.root).mpr
    refine ⟨U,?_⟩
    unfold omegaSelectedWordNode
    dsimp only [U,s]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact hu
  · apply (omegaSelectedWordReach_iff_image TreeN.zero s.root q d.root).mpr
    refine ⟨V,?_⟩
    unfold omegaSelectedWordNode
    dsimp only [V,s]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact hv

private theorem p3eg_base_le_succ (z : TreeZ) : TreeZ.LE z (z + TreeZ.oneZ) := by
  have h : TreeZ.LE (𝟘 : TreeZ) 𝟙 := by
    rw [← TreeZ.ofN_zero, ← TreeZ.ofN_one]
    exact TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one)
  have hz := TreeZ.add_le_add_left z h
  rw [add_zero] at hz
  exact hz

private theorem p3eg_succ_not_le (z : TreeZ) : ¬ TreeZ.LE (z + TreeZ.oneZ) z := by
  intro h
  have he := TreeZ.le_antisymm h (p3eg_base_le_succ z)
  have he' : z + (𝟙 : TreeZ) = z + 𝟘 := by
    rw [add_zero]
    exact he
  exact TreeZ.zero_ne_one (CRing.add_left_cancel he').symm

theorem p3eg_finite_base_upper (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ z : TreeZ, ∀ e, InL e F → TreeZ.LE (omegaBase e.1) z := by
  induction F with
  | nil => exact ⟨TreeZ.zeroZ,fun _ h => h.elim⟩
  | cons e F ih =>
    obtain ⟨z,hz⟩ := ih
    cases TreeZ.le_total (omegaBase e.1) z with
    | inl h =>
      refine ⟨z,?_⟩
      intro f hf
      cases hf with
      | inl he => rw [he]; exact h
      | inr ht => exact hz f ht
    | inr h =>
      refine ⟨omegaBase e.1,?_⟩
      intro f hf
      cases hf with
      | inl he => rw [he]; exact TreeZ.le_refl _
      | inr ht => exact TreeZ.le_trans (hz f ht) h

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "E" => omegaHaarCompletion_energy o
local notation "D" => omegaHaarCompletion_difference o
local notation "R" => omegaHaarCompletion_residual o
local notation "W" => p3ebIncrement o

theorem p3eg_arity_residual_mono (v : OmegaNode TreeN.zero) (b c : TreeN) (h : TreeN.PathLE b c) (x : H) :
    E (R ⟨v,c⟩ x) ≤ E (R ⟨v,b⟩ x) :=
  r185Residual_anchor_monotone o _ _ (p3eg_arity_order v b c h) x

theorem p3eg_inner_tail (x : H) (k : TreeN) :
    ∃ z : TreeZ, ∀ t : TreeZ, TreeZ.LE z t → ∀ b : TreeN,
      E (P ⟨.spine t,b⟩ x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨F,_,_,hF⟩ := p3bc_finite_density o x k
  obtain ⟨z,hz⟩ := p3eg_finite_base_upper F
  refine ⟨z + TreeZ.oneZ,?_⟩
  intro t ht b
  apply TreeR.le_trans (p3ef_spine_past_energy_bound o t b F x ?_) hF
  intro e he h
  exact p3eg_succ_not_le z (TreeZ.le_trans ht (TreeZ.le_trans h (hz e he)))

theorem p3eg_spine_window_exhaustion (x : H) (k : TreeN) (bmin : TreeN) :
    ∃ z t : TreeZ, ∃ b : TreeN, TreeN.PathLE bmin b ∧
      OmegaHaarAnchorLE ⟨.spine z,b⟩ ⟨.spine t,b⟩ ∧
      E (D x (W ⟨.spine z,b⟩ ⟨.spine t,b⟩ x)) ≤
        TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨z,hz⟩ := p3eg_inner_tail o x k
  obtain ⟨a,ha⟩ := r185Directed_response_energy o x k
  obtain ⟨t,b,hat,hzt⟩ := p3eg_spine_common a ⟨.spine z,bmin⟩
  have hn : OmegaHaarAnchorLE ⟨.spine z,b⟩ ⟨.spine t,b⟩ := ⟨TreeN.le_refl _,hzt.2⟩
  refine ⟨z,t,b,hzt.1,hn,?_⟩
  rw [p3ed_window_error o _ _ hn]
  exact TreeR.add_le_add (hz z (TreeZ.le_refl _) b) (ha _ hat)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eg_arity_order
#print axioms LocalStar.Rootless.p3eg_spine_common
#print axioms LocalStar.Rootless.p3eg_finite_base_upper
#print axioms LocalStar.Rootless.p3eg_arity_residual_mono
#print axioms LocalStar.Rootless.p3eg_inner_tail
#print axioms LocalStar.Rootless.p3eg_spine_window_exhaustion
