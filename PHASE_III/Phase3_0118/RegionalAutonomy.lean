import Phase3_0118.RegionalAccess
import Phase3_0100.GlobalCommutant

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g
local notation "W" => p3dkPrimitiveWordExpr

theorem p3dp_boundary_future_now_iff (r : OmegaHaarAnchorIndex)
    (F G : R181ResponseExpr → TreeR QStar)
    (hF : ∀ X Y : R181ResponseExpr, (∀ x : H, ev X x = ev Y x) → F X = F Y)
    (hG : ∀ X Y : R181ResponseExpr, (∀ x : H, ev X x = ev Y x) → G X = G Y) :
    p3dnRestrictedFutureEqual (r185ConeRegion r) (p3accBoundaryAlphabet r) F G ↔
      ∀ X : R181ResponseExpr, r185RegionExpr (r185ConeRegion r) X → F X = G X := by
  constructor
  · intro h X hX
    exact h [] X (fun _ ha => False.elim ha) hX
  · intro h w X hw hX
    obtain ⟨Y,hY,he⟩ := p3acc_boundary_word_has_regional_readout g r w hw X hX
    exact (hF _ _ he).trans ((h Y hY).trans (hG _ _ he).symm)

theorem p3dp_boundary_energy_fixed (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (x : H) :
    B (P r (ev (W w) x)) (P r (ev (W w) x)) = B (P r x) (P r x) := by
  rw [p3acc_boundary_word_commute g r w hw x]
  exact p3dk_primitive_word_pair g w (P r x) (P r x)

theorem p3dp_controller_pair_factor (r s : OmegaHaarAnchorIndex)
    (hrs : OmegaHaarAnchorLE r s) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet s a) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x y : H) (hx : P s x = x) :
    B x (ev (p3dmPullWord w X) y) = B x (ev (p3dmPullWord w X) (P s y)) := by
  have hXs : r185RegionExpr (r185ConeRegion s) X :=
    r185RegionExpr_mono _ _ (fun d hd => omegaHaarAnchorLE_trans d r s hd hrs) X hX
  calc
    _ = B (P s x) (ev (p3dmPullWord w X) y) := congrArg (fun t => B t _) hx.symm
    _ = B x (P s (ev (p3dmPullWord w X) y)) := omegaHaarCompletion_reminimize_selfAdjoint g s x _
    _ = _ := congrArg (B x) (p3acc_boundary_pullback_commute g s w hw X hXs y)

theorem p3dp_boundary_coherence_equal (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x y : H) (hx : P r x = x) (hy : P r y = Z)
    (k : TreeR QStar) :
    cnna113CoherentRead g x y k (r181AlgebraClass g (p3dmPullWord w X)) =
      cnna113MixtureRead g x y k (r181AlgebraClass g (p3dmPullWord w X)) := by
  have h1 := p3acc_boundary_history_cross_read_zero g r w hw X hX x y hx hy
  have hp : P r (ev (p3dmPullWord w X) x) = ev (p3dmPullWord w X) x := by
    rw [p3acc_boundary_pullback_commute g r w hw X hX x,hx]
  have h2 : B y (ev (p3dmPullWord w X) x) = 𝟘 := by
    calc
      _ = B y (P r (ev (p3dmPullWord w X) x)) := congrArg (B y) hp.symm
      _ = B (P r y) (ev (p3dmPullWord w X) x) := (omegaHaarCompletion_reminimize_selfAdjoint g r y _).symm
      _ = _ := by rw [hy,omegaHaarCompletion_pair_zero_left]
  rw [cnna113_coherence_defect]
  change cnna113MixtureRead g x y k (r181AlgebraClass g (p3dmPullWord w X)) +
    k * (B x (ev (p3dmPullWord w X) y) + B y (ev (p3dmPullWord w X) x)) = _
  rw [h1,h2,add_zero,mul_zero,add_zero]

theorem p3dp_all_boundaries_word_scalar (w : List OmegaHaarAnchorIndex)
    (hc : ∀ r x, P r (ev (W w) x) = ev (W w) (P r x)) :
    ∃ k : TreeR QStar, ∀ x : H, ev (W w) x = omegaHaarCompletion_scale g k x := by
  refine ⟨p3cxAnchorScalar g (ev (W w)) ⟨g,TreeN.zero⟩,?_⟩
  intro x
  exact p3cx_global_real_commutant_scalar g (ev (W w)) (fun r u => (hc r u).symm)
    (r181ResponseEval_add g (W w)) (r181ResponseEval_scale g (W w)) x

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dp_boundary_future_now_iff
#print axioms LocalStar.Rootless.p3dp_boundary_energy_fixed
#print axioms LocalStar.Rootless.p3dp_controller_pair_factor
#print axioms LocalStar.Rootless.p3dp_boundary_coherence_equal
#print axioms LocalStar.Rootless.p3dp_all_boundaries_word_scalar
