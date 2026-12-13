import Rootless_Global.G736GreenPathPrefix
import Rootless_Global.G199GreenPairing

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

variable (a r t : OmegaNode TreeN.zero)

def p3bqGreenPinnedColumn (x : OmegaNode TreeN.zero) : QStar :=
  omegaGreenUnitColumn a t x + (-(omegaGreenUnitColumn a t r * inv (omegaGreenUnitColumn a r r))) * omegaGreenUnitColumn a r x

theorem p3bq_green_pin_anchor : p3bqGreenPinnedColumn a r t a = 𝟘 := by
  unfold p3bqGreenPinnedColumn
  simp only [r190Green_anchor_zero,mul_zero,add_zero]

theorem p3bq_green_pin_zero (har : a ≠ r) : p3bqGreenPinnedColumn a r t r = 𝟘 := by
  have hn : omegaGreenUnitColumn a r r ≠ 𝟘 := by
    rw [omegaGreen_diagonal_unconditional]
    exact LocalStar.ne_zero_of_pos (omegaComputedDistance_cast_positive a r har)
  unfold p3bqGreenPinnedColumn
  rw [neg_mul,mul_assoc,inv_mul_cancel' hn,mul_one,add_neg_cancel]

theorem p3bq_green_pin_prefix (x : OmegaNode TreeN.zero) :
    p3bqGreenPinnedColumn a r t x =
      natCast (r190CommonAnchorEdges a t x) +
      (-(natCast (r190CommonAnchorEdges a t r) * inv (natCast (omegaComputedDistance a r)))) *
        natCast (r190CommonAnchorEdges a r x) := by
  unfold p3bqGreenPinnedColumn
  rw [r190Green_common_edge_count a t x,r190Green_common_edge_count a t r,
    omegaGreen_diagonal_unconditional,r190Green_common_edge_count a r x]

theorem p3bq_green_pin_reproduces (har : a ≠ r) (hat : a ≠ t)
    (B : List (OmegaNode TreeN.zero))
    (hr : ∀ x, InL x [a,r] → InL x B) (ht : ∀ x, InL x [a,t] → InL x B)
    (g : OmegaNode TreeN.zero → QStar) (ga : g a = 𝟘) (gr : g r = 𝟘) :
    omegaIndependentBoundaryCurrentValue a B (ht a (Or.inl rfl)) (p3bqGreenPinnedColumn a r t) g = g t := by
  unfold p3bqGreenPinnedColumn
  rw [omegaCurrentValue_linear_source,
    omegaGreenUnitColumn_current_test a t hat B ht,
    omegaGreenUnitColumn_current_test a r har B hr,ga,gr]
  simp only [neg_zero,add_zero,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bqGreenPinnedColumn
#print axioms LocalStar.Rootless.p3bq_green_pin_anchor
#print axioms LocalStar.Rootless.p3bq_green_pin_zero
#print axioms LocalStar.Rootless.p3bq_green_pin_prefix
#print axioms LocalStar.Rootless.p3bq_green_pin_reproduces
