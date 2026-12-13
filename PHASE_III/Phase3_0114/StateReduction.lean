import Phase3_0099.RegionalScalar
import Phase3_0103.MonitoredEffects
import Rootless_Global.G670HaarCompressionDefect
import Rootless_Global.G703HaarSectorResidualProjection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Alg" => R181ResponseAlgebra p
local notation "B" => omegaHaarCompletion_pair p
local notation "S" => omegaHaarCompletion_scale p
local notation "D" => omegaHaarCompletion_difference p
local notation "ev" => r181AlgebraRep p
local notation "ω" => r185VectorState p
local notation "Z" => omegaHaarCompletion_zero p

theorem p3dl_rank_state_read (X : R181ResponseExpr) (x u : H) (k : TreeR QStar)
    (hx : ∀ y, r181ResponseEval p X y = S (k * B x y) x) :
    ω u (r181AlgebraClass p X) = k * (B x u * B x u) := by
  change B u (r181ResponseEval p X u) = _
  rw [hx,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p u x,mul_assoc]

theorem p3dl_state_conjugation (X A : Alg) (u : H) :
    ω (ev X u) A = ω u (r181AlgebraMul p (r181AlgebraStar p X) (r181AlgebraMul p A X)) := by
  unfold r185VectorState
  rw [r181AlgebraMul_rep,r181AlgebraMul_rep,← r181AlgebraStar_adjoint p X]

theorem p3dl_response_difference (A : Alg) (u v : H) : ev A (D u v) = D (ev A u) (ev A v) := by
  unfold omegaHaarCompletion_difference
  rw [← r184Scale_minusOne p v,r181AlgebraRep_add,r181AlgebraRep_scale,r184Scale_minusOne]

theorem p3dl_state_split (A : Alg) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (hi : ∀ u, P (P u) = P u) (hc : ∀ u, P (ev A u) = ev A (P u)) (u : H) :
    ω u A = ω (P u) A + ω (D u (P u)) A := by
  have hs := r179Projection_split_pair p P hP hi u (ev A u)
  rw [hc u,← p3dl_response_difference p A u (P u)] at hs
  exact hs

theorem p3dl_cone_state_split (a : OmegaHaarAnchorIndex) (A : Alg)
    (hA : r185RegionAlgebra p (r185ConeRegion a) A) :
    ∃ k : TreeR QStar, ∀ u : H,
      ω u A = ω (omegaHaarCompletion_reminimize p a u) A +
        k * B (D u (omegaHaarCompletion_reminimize p a u)) (D u (omegaHaarCompletion_reminimize p a u)) := by
  obtain ⟨k,hk⟩ := p3cw_cone_algebra_outside p a A hA
  refine ⟨k,?_⟩
  intro u
  let P := omegaHaarCompletion_reminimize p a
  have hc (v : H) : P (ev A v) = ev A (P v) := by
    have he := congrArg (fun X => ev X v) (r185Cone_parent_central p a A hA)
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at he
    exact he
  have hz : P (D u (P u)) = Z := by
    change omegaHaarCompletion_reminimize p a (D u (P u)) = Z
    rw [omegaHaarCompletion_reminimize_difference]
    change D (P u) (P (P u)) = Z
    rw [show P (P u) = P u from omegaHaarCompletion_reminimize_idem p a u]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  have hs := p3dl_state_split p A P (omegaHaarCompletion_reminimize_selfAdjoint p a)
    (omegaHaarCompletion_reminimize_idem p a) hc u
  change ω u A = ω (P u) A + k * B (D u (P u)) (D u (P u))
  rw [hs]
  unfold r185VectorState
  rw [hk _ hz,omegaHaarCompletion_pair_scale_right]

private theorem varianceScalarCheck :
    PolyId.polyCheck
      (PolyId.PE.var TreeN.zero + -(PolyId.PE.var TreeN.one * PolyId.PE.var TreeN.one) +
        -(PolyId.PE.var TreeN.one * PolyId.PE.var TreeN.one + -(PolyId.PE.var TreeN.one * PolyId.PE.var TreeN.one)))
      (PolyId.PE.var TreeN.zero + -(PolyId.PE.var TreeN.one * PolyId.PE.var TreeN.one)) = true := by decide +kernel

theorem p3dl_state_variance (A : Alg) (u : H) (hu : B u u = 𝟙) :
    B (D (ev A u) (S (ω u A) u)) (D (ev A u) (S (ω u A) u)) =
      ω u (r181AlgebraMul p (r181AlgebraStar p A) A) + -(ω u A * ω u A) := by
  let x := ω u A
  have hx : B u (ev A u) = x := rfl
  have hy : B (ev A u) u = x := (omegaHaarCompletion_pair_comm p (ev A u) u).trans hx
  change B (D (ev A u) (S x u)) (D (ev A u) (S x u)) =
    ω u (r181AlgebraMul p (r181AlgebraStar p A) A) + -(x*x)
  rw [r185VectorState_pair,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,hy,omegaHaarCompletion_pair_scale_left,hx,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu,mul_one]
  exact PolyId.polyCheck_sound (PolyId.lookup [B (ev A u) (ev A u),x]) varianceScalarCheck

theorem p3dl_state_variance_nonneg (A : Alg) (u : H) (hu : B u u = 𝟙) :
    𝟘 ≤ ω u (r181AlgebraMul p (r181AlgebraStar p A) A) + -(ω u A * ω u A) := by
  rw [← p3dl_state_variance p A u hu]
  exact omegaHaarCompletion_pair_nonneg p _

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dl_rank_state_read
#print axioms LocalStar.Rootless.p3dl_state_conjugation
#print axioms LocalStar.Rootless.p3dl_response_difference
#print axioms LocalStar.Rootless.p3dl_state_split
#print axioms LocalStar.Rootless.p3dl_cone_state_split

#print axioms LocalStar.Rootless.p3dl_state_variance
#print axioms LocalStar.Rootless.p3dl_state_variance_nonneg
