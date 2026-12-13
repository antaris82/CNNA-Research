import Phase3_0121.LayerLimits
import Phase3_0007.SquareSeries

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "A" => omegaHaarCompletion_add g
local notation "D" => omegaHaarCompletion_difference g
local notation "Z" => omegaHaarCompletion_zero g
local notation "L" => p3dsLayerSum g

theorem p3dt_layer_append (u v : List OmegaHaarAnchorIndex) (x : H) :
    L (appL u v) x = A (L u x) (L v x) := by
  induction u with
  | nil => exact (omegaHaarCompletion_zero_add g _).symm
  | cons a u ih =>
    change A (omegaHaarCompletion_reminimize g a x) (L (appL u v) x) =
      A (A (omegaHaarCompletion_reminimize g a x) (L u x)) (L v x)
    rw [ih,omegaHaarCompletion_add_assoc]

theorem p3dt_layer_edge_packet_zero (w : List OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (c : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (he : ∀ e, InL e F → L w (r163EdgeUnit g e) = Z) : L w (r164EdgeSum g F c) = Z := by
  induction F with
  | nil => exact r165SelfAdjoint_zero g _ (p3ds_layer_selfAdjoint g w)
  | cons e F ih =>
    change L w (A (omegaHaarCompletion_scale g (c e) (r163EdgeUnit g e)) (r164EdgeSum g F c)) = Z
    rw [p3ds_layer_add,r165SelfAdjoint_scale g _ (p3ds_layer_selfAdjoint g w),
      he e (Or.inl rfl),ih (fun f hf => he f (Or.inr hf)),omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_add_zero]

theorem p3dt_layer_tail_dist (u v : List OmegaHaarAnchorIndex) (x : H) :
    r73HaarSqDist g (L (appL u v) x) (L u x) = r73HaarSqDist g (L v x) Z := by
  unfold r73HaarSqDist
  rw [p3dt_layer_append]
  apply congrArg (omegaHaarCompletion_energy g)
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right]
  rw [add_comm (B y (L u x)) (B y (L v x)),add_assoc,add_neg_cancel,add_zero]
  rw [neg_zero,add_zero]

theorem p3dt_layer_tail_proxy (u v : List OmegaHaarAnchorIndex) (hv : p3dsLayerDisjoint v)
    (x y : H) (hy : L v y = Z) :
    r73HaarSqDist g (L (appL u v) x) (L u x) ≤ r73HaarSqDist g x y := by
  rw [p3dt_layer_tail_dist,← hy]
  exact p3ds_layer_dist_contract g v hv x y

end

theorem p3dt_side_edge_omitted (a : OmegaHaarAnchorIndex) (z : TreeZ) (c : TreeN)
    (hc : c ≠ TreeN.zero) (w : Word TreeN) (ha : a.root = .side z c hc w)
    (e : OmegaOrientedEdge TreeN.zero) (he : omegaBase e.1 ≠ z) (n : TreeN) :
    ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n) := by
  intro hm
  obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp (r251_edge_source_reach a e n hm)
  change omegaDescend TreeN.zero a.root (ArityEmbedding.wordOmega v) = e.1 at hv
  rw [ha,p3sel_side_descend_base] at hv
  exact he ((congrArg omegaBase hv).symm)

def p3dtCutRadius : List (OmegaOrientedEdge TreeN.zero) → TreeN
  | [] => TreeN.zero
  | e::F => TreeZ.absN (omegaBase e.1) + p3dtCutRadius F

theorem p3dt_cut_radius_bound (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e F) : TreeN.PathLE (TreeZ.absN (omegaBase e.1)) (p3dtCutRadius F) := by
  induction F with
  | nil => exact he.elim
  | cons f F ih =>
    change TreeN.PathLE (TreeZ.absN (omegaBase e.1)) (TreeZ.absN (omegaBase f.1) + p3dtCutRadius F)
    rcases he with he | he
    · subst e
      exact TreeN.le_add _ _
    · apply TreeN.le_trans (ih he)
      rw [TreeN.add_comm]
      exact TreeN.le_add _ _

section
variable (g : OmegaNode TreeN.zero) (input : OmegaHaarNamedEnergyCauchy g)
local notation "X" => omegaHaarNamedEnergy_class g input
local notation "F" => OmegaPrimitiveTruncationData.cuts (omegaHaarNamedEnergyLimit_truncation g input)
local notation "L" => p3dsLayerSum g

def p3dtSideModulus (k : TreeN) : TreeN := p3dtCutRadius (F k)

def P3dtSideSchedule (cuts : TreeN → List OmegaHaarAnchorIndex) : Prop :=
  ∀ n m, TreeN.PathLE n m → ∃ v : List OmegaHaarAnchorIndex,
    cuts m = appL (cuts n) v ∧ p3dsLayerDisjoint v ∧
    ∀ a, InL a v → (∃ (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (w : Word TreeN), a.root = .side z c hc w) ∧
      TreeN.PathLT n (TreeZ.absN (omegaBase a.root))

theorem p3dt_side_ordered_bound (cuts : TreeN → List OmegaHaarAnchorIndex) (hs : P3dtSideSchedule cuts)
    (k n m : TreeN) (hn : TreeN.PathLE (p3dtSideModulus g input k) n) (hm : TreeN.PathLE n m) :
    r73HaarSqDist g (L (cuts m) X) (L (cuts n) X) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨v,he,hv,ht⟩ := hs n m hm
  let Y := r164EdgeProjection g (F k) X
  have hz : L v Y = omegaHaarCompletion_zero g := by
    apply p3dt_layer_edge_packet_zero
    intro e he'
    apply p3ds_layer_edge_zero
    intro a ha l
    obtain ⟨⟨z,c,hc,w,hr⟩,hb⟩ := ht a ha
    apply p3dt_side_edge_omitted a z c hc w hr e _ l
    intro h
    have hl := TreeN.le_trans (p3dt_cut_radius_bound (F k) e he') hn
    rw [hr] at hb
    change TreeN.PathLT n (TreeZ.absN z) at hb
    rw [h] at hl
    exact TreeN.not_lt_of_le hl hb
  rw [he]
  have hd := p3dt_layer_tail_proxy g (cuts n) v hv X Y hz
  have hY := p3bc_named_density g input k
  have hprec : TreeN.PathLE k (TreeN.succ (k+k)) := TreeN.le_trans (TreeN.le_add k k) (TreeN.le_succ _)
  exact TreeR.le_trans hd (TreeR.le_trans hY (TreeR.ofQ_le_ofQ (eps_le_eps hprec)))

theorem p3dt_side_named_limit (cuts : TreeN → List OmegaHaarAnchorIndex) (hs : P3dtSideSchedule cuts) :
    ∃ U : OmegaHaarNamedEnergyCompletion g, OmegaHaarCompletionConverges g (fun n => L (cuts n) X) U := by
  apply p3ds_layer_named_limit g input cuts (p3dtSideModulus g input)
  intro k n m hn hm
  rcases TreeN.lt_or_eq_or_gt n m with hlt | he | hgt
  · rw [p3g_sqdist_symm g]
    exact p3dt_side_ordered_bound g input cuts hs k n m hn (TreeN.le_of_lt hlt)
  · subst m
    exact p3dt_side_ordered_bound g input cuts hs k n n hn (TreeN.le_refl n)
  · exact p3dt_side_ordered_bound g input cuts hs k m n hm (TreeN.le_of_lt hgt)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dt_layer_append
#print axioms LocalStar.Rootless.p3dt_layer_edge_packet_zero
#print axioms LocalStar.Rootless.p3dt_layer_tail_dist
#print axioms LocalStar.Rootless.p3dt_layer_tail_proxy
#print axioms LocalStar.Rootless.p3dt_side_edge_omitted
#print axioms LocalStar.Rootless.p3dtCutRadius
#print axioms LocalStar.Rootless.p3dt_cut_radius_bound
#print axioms LocalStar.Rootless.p3dtSideModulus
#print axioms LocalStar.Rootless.P3dtSideSchedule
#print axioms LocalStar.Rootless.p3dt_side_ordered_bound
#print axioms LocalStar.Rootless.p3dt_side_named_limit
