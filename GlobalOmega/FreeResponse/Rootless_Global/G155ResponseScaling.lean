import Rootless_Global.G120BoundaryGaugeDescent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaIndependentFlux_source_scale
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (s B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v) h (s * B) := by
  have hz : OmegaIndependentBoundaryFlux anchor vs (fun _ => 𝟘) h 𝟘 :=
    omegaIndependentFlux_constant_source_zero anchor vs ha (fun _ => 𝟘) h 𝟘
      (fun _ _ => rfl)
  have ht := omegaIndependentFlux_linear_source anchor vs ha (fun _ => 𝟘) g h s 𝟘 B hz hB
  have hg : (fun v => (𝟘 : QStar) + s * g v) = (fun v => s * g v) := by
    funext v
    exact zero_add _
  rw [hg, zero_add] at ht
  exact ht

theorem omegaInverseScale_eq_iff_square (s B : QStar) (hs : s ≠ 𝟘) :
    inv s * B = s * B ↔ (s * s) * B = B := by
  constructor
  · intro h
    have ht := congrArg (fun x : QStar => s * x) h
    rw [← mul_assoc, LocalStar.mul_inv_self hs, one_mul, ← mul_assoc] at ht
    exact ht.symm
  · intro h
    have ht := congrArg (fun x : QStar => inv s * x) h
    rw [mul_assoc s s B, ← mul_assoc (inv s) s (s * B), LocalStar.inv_mul_self hs, one_mul] at ht
    exact ht.symm

theorem omegaIndependentFlux_inverseScale_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (s B : QStar)
    (hs : s ≠ 𝟘)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v) h (inv s * B) ↔
      (s * s) * B = B := by
  have hScale := omegaIndependentFlux_source_scale anchor vs ha g h s B hB
  constructor
  · intro hBoost
    apply (omegaInverseScale_eq_iff_square s B hs).mp
    exact omegaIndependentBoundaryFlux_unique anchor vs ha (fun v => s * g v) h
      (inv s * B) (s * B) hBoost hScale
  · intro he
    have hv := (omegaInverseScale_eq_iff_square s B hs).mpr he
    rw [hv]
    exact hScale

theorem omegaIndependentFlux_inverseScale_nonzero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (s B : QStar)
    (hs : s ≠ 𝟘) (hB0 : B ≠ 𝟘)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B)
    (hBoost : OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v) h (inv s * B)) :
    s * s = 𝟙 := by
  have ht := (omegaIndependentFlux_inverseScale_iff anchor vs ha g h s B hs hB).mp hBoost
  have hc : B * (s * s) = B * 𝟙 := by
    calc
      B * (s * s) = (s * s) * B := mul_comm _ _
      _ = B := ht
      _ = B * 𝟙 := (mul_one B).symm
  exact TField.mul_left_cancel' hB0 hc

theorem omegaIndependentDiagonalBoost_nonconstant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) (s B : QStar)
    (hs : s ≠ 𝟘)
    (hne : ∃ v, InL v vs ∧ g v ≠ g anchor)
    (hB : OmegaIndependentBoundaryFlux anchor vs g g B)
    (hBoost : OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v) g (inv s * B)) :
    s * s = 𝟙 := by
  have hB0 : B ≠ 𝟘 := by
    intro he
    subst B
    obtain ⟨v, hv, hne⟩ := hne
    exact hne (omegaIndependentFlux_zero_diagonal_constant_trace anchor vs ha g hB v hv)
  exact omegaIndependentFlux_inverseScale_nonzero anchor vs ha g g s B hs hB0 hB hBoost

theorem omegaIndependentFlux_oppositeTestScale_invariant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (s B : QStar)
    (hs : s ≠ 𝟘)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v)
      (fun v => inv s * h v) B := by
  have hScale := omegaIndependentFlux_source_scale anchor vs ha g h s B hB
  have hzero : OmegaIndependentBoundaryFlux anchor vs (fun v => s * g v)
      (fun _ => 𝟘) 𝟘 :=
    omegaIndependentFlux_constant_test_zero anchor vs ha (fun v => s * g v)
      (fun _ => 𝟘) 𝟘 (fun _ _ => rfl)
  have ht := omegaIndependentFlux_linear_test anchor vs ha (fun v => s * g v)
    (fun _ => 𝟘) h (inv s) 𝟘 (s * B) hzero hScale
  have htest : (fun v => (𝟘 : QStar) + inv s * h v) = (fun v => inv s * h v) := by
    funext v
    exact zero_add _
  rw [htest, zero_add, ← mul_assoc, LocalStar.inv_mul_self hs, one_mul] at ht
  exact ht

end Rootless
end LocalStar
