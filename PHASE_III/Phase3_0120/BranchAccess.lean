import Phase3_0118.RegionalAutonomy
import Phase3_0119.EdgeTransport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g

theorem p3dr_outside_binary_cases (r a : OmegaHaarAnchorIndex) (hr : r.b = TreeN.zero)
    (ha : ¬ OmegaInCone TreeN.zero r.root a.root) :
    OmegaHaarAnchorLE r a ∨ R251EdgeDisjoint r a := by
  rcases r251_sector_cases r a with h|h|h|h|h
  · exact Or.inl h
  · obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h.2
    exact (ha ⟨ArityEmbedding.wordOmega w,hw⟩).elim
  · exact Or.inr h
  · obtain ⟨o,b,f,c,w,_,er,ea⟩ := h
    apply False.elim
    apply ha
    rw [er,ea]
    exact ⟨ArityEmbedding.wordOmega (c::w),rfl⟩
  · have hh := p3cz_cross_arity_strict a r h
    rw [hr] at hh
    exact (TreeN.not_lt_of_le (TreeN.zero_le _) hh).elim

theorem p3dr_outside_binary_scalar (r a : OmegaHaarAnchorIndex) (hr : r.b = TreeN.zero)
    (ha : ¬ OmegaInCone TreeN.zero r.root a.root) :
    ∃ k : TreeR QStar, ∀ x : H, P r x = x → P a x = S k x := by
  cases p3dr_outside_binary_cases r a hr ha with
  | inl h =>
    refine ⟨𝟙,fun x hx => ?_⟩
    calc
      _ = P a (P r x) := congrArg (P a) hx.symm
      _ = P r x := omegaHaarCompletion_reminimize_nested_up g r a h x
      _ = S 𝟙 x := hx.trans (omegaHaarCompletion_scale_one g x).symm
  | inr h =>
    refine ⟨𝟘,fun x hx => ?_⟩
    calc
      _ = P a (P r x) := congrArg (P a) hx.symm
      _ = Z := omegaHaarCompletion_reminimize_disjoint_zero g a r x (fun e => (h e).symm)
      _ = S 𝟘 x := (omegaHaarCompletion_scale_zero g x).symm

theorem p3dr_scalar_expr (r : OmegaHaarAnchorIndex) (L : R185Region)
    (hL : ∀ a, L a → ∃ k : TreeR QStar, ∀ x : H, P r x = x → P a x = S k x)
    (X : R181ResponseExpr) (hX : r185RegionExpr L X) :
    ∃ k : TreeR QStar, ∀ x : H, P r x = x → ev X x = S k x := by
  induction X with
  | unit => exact ⟨𝟙,fun x _ => (omegaHaarCompletion_scale_one g x).symm⟩
  | sector a => exact hL a hX
  | sum X Y ihx ihy =>
    obtain ⟨k,hk⟩ := ihx hX.1
    obtain ⟨l,hl⟩ := ihy hX.2
    refine ⟨k+l,fun x hx => ?_⟩
    change omegaHaarCompletion_add g (ev X x) (ev Y x) = _
    rw [hk x hx,hl x hx,omegaHaarCompletion_scale_add_scalar]
  | scale k X ih =>
    obtain ⟨l,hl⟩ := ih hX
    refine ⟨k*l,fun x hx => ?_⟩
    change S k (ev X x) = _
    rw [hl x hx,omegaHaarCompletion_scale_mul]
  | product X Y ihx ihy =>
    obtain ⟨k,hk⟩ := ihx hX.1
    obtain ⟨l,hl⟩ := ihy hX.2
    refine ⟨l*k,fun x hx => ?_⟩
    change ev X (ev Y x) = _
    rw [hl x hx,r181ResponseEval_scale,hk x hx,omegaHaarCompletion_scale_mul]

theorem p3dr_outside_binary_expr (r : OmegaHaarAnchorIndex) (hr : r.b = TreeN.zero)
    (X : R181ResponseExpr) (hX : r185RegionExpr (fun a => ¬ OmegaInCone TreeN.zero r.root a.root) X) :
    ∃ k : TreeR QStar, ∀ x : H, P r x = x → ev X x = S k x :=
  p3dr_scalar_expr g r _ (fun a ha => p3dr_outside_binary_scalar g r a hr ha) X hX

theorem p3dr_scalar_coherence (r : OmegaHaarAnchorIndex) (X : R181ResponseExpr)
    (hX : ∃ k : TreeR QStar, ∀ x : H, P r x = x → ev X x = S k x)
    (x y : H) (hx : P r x = x) (hy : P r y = y) (hxy : B x y = 𝟘) (k : TreeR QStar) :
    cnna113CoherentRead g x y k (r181AlgebraClass g X) =
      cnna113MixtureRead g x y k (r181AlgebraClass g X) := by
  obtain ⟨s,hs⟩ := hX
  rw [cnna113_coherence_defect]
  change cnna113MixtureRead g x y k (r181AlgebraClass g X) +
    k*(B x (ev X y)+B y (ev X x)) = _
  rw [hs y hy,hs x hx,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm g y x,hxy]
  simp only [mul_zero,add_zero]

theorem p3dr_outside_binary_word_read (r : OmegaHaarAnchorIndex) (hr : r.b = TreeN.zero)
    (w : List OmegaHaarAnchorIndex) (hw : ∀ a, InL a w → ¬ OmegaInCone TreeN.zero r.root a.root)
    (X : R181ResponseExpr) (hX : r185RegionExpr (fun a => ¬ OmegaInCone TreeN.zero r.root a.root) X)
    (x y : H) (hx : P r x = x) (hy : P r y = y) (hxy : B x y = 𝟘) (k : TreeR QStar) :
    cnna113CoherentRead g x y k (r181AlgebraClass g (.product (p3dkPrimitiveWordExpr w) X)) =
      cnna113MixtureRead g x y k (r181AlgebraClass g (.product (p3dkPrimitiveWordExpr w) X)) :=
  p3dr_scalar_coherence g r _ (p3dr_outside_binary_expr g r hr (.product (p3dkPrimitiveWordExpr w) X)
    (And.intro (p3dk_primitive_word_local _ w hw) hX)) x y hx hy hxy k

theorem p3dr_omitted_edge_unit (a : OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    P a (r163EdgeUnit g e) = Z := by
  apply omegaHaarCompletion_pair_ext g
  intro x
  rw [← omegaHaarCompletion_reminimize_selfAdjoint g a x (r163EdgeUnit g e), r163EdgeUnit_pair,
    omegaHaarCompletion_reminimize_omittedEdge_zero g a x e he,omegaHaarCompletion_pair_zero_right]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dr_outside_binary_cases
#print axioms LocalStar.Rootless.p3dr_outside_binary_scalar
#print axioms LocalStar.Rootless.p3dr_scalar_expr
#print axioms LocalStar.Rootless.p3dr_outside_binary_expr
#print axioms LocalStar.Rootless.p3dr_scalar_coherence
#print axioms LocalStar.Rootless.p3dr_outside_binary_word_read
#print axioms LocalStar.Rootless.p3dr_omitted_edge_unit
