import Rootless_Global.G0j13IntrinsicEnergyResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaAddConstant_cancel (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar) :
    omegaAddConstant axis (omegaAddConstant axis U a) (-a) = U := by
  funext v
  change (U v + a) + -a = U v
  rw [add_assoc, add_neg_cancel, add_zero]

theorem omegaFiniteFreeResponse_gauge
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E a : QStar)
    (h : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse vs
      (omegaAddConstant TreeN.zero g a)
      (omegaAddConstant TreeN.zero U a) E := by
  obtain ⟨hTrace, hBound, hMin⟩ := h
  refine ⟨?_, omegaEnergyBound_addConstant TreeN.zero U a E hBound, ?_⟩
  · intro v hv
    change U v + a = g v + a
    rw [hTrace v hv]
  · intro V M hV hM
    have hBack : ∀ v, InL v vs →
        omegaAddConstant TreeN.zero V (-a) v = g v := by
      intro v hv
      have hval : V v = g v + a := hV v hv
      change V v + -a = g v
      rw [hval, add_assoc, add_neg_cancel, add_zero]
    exact hMin (omegaAddConstant TreeN.zero V (-a)) M hBack
      (omegaEnergyBound_addConstant TreeN.zero V (-a) M hM)

theorem omegaFiniteFreeResponse_gauge_iff
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E a : QStar) :
    OmegaFiniteFreeResponse vs g U E ↔
      OmegaFiniteFreeResponse vs
        (omegaAddConstant TreeN.zero g a)
        (omegaAddConstant TreeN.zero U a) E := by
  constructor
  · exact omegaFiniteFreeResponse_gauge vs g U E a
  · intro h
    have hBack := omegaFiniteFreeResponse_gauge vs
      (omegaAddConstant TreeN.zero g a)
      (omegaAddConstant TreeN.zero U a) E (-a) h
    rw [omegaAddConstant_cancel TreeN.zero g a,
      omegaAddConstant_cancel TreeN.zero U a] at hBack
    exact hBack

theorem omegaFiniteFreeEnergy_gauge_iff
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E a : QStar) :
    OmegaFiniteFreeEnergy vs g E ↔
      OmegaFiniteFreeEnergy vs (omegaAddConstant TreeN.zero g a) E := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := h
    exact ⟨omegaAddConstant TreeN.zero U a,
      omegaFiniteFreeResponse_gauge vs g U E a hU⟩
  · intro h
    obtain ⟨V, hV⟩ := h
    have hBack := omegaFiniteFreeResponse_gauge vs
      (omegaAddConstant TreeN.zero g a) V E (-a) hV
    rw [omegaAddConstant_cancel TreeN.zero g a] at hBack
    exact ⟨omegaAddConstant TreeN.zero V (-a), hBack⟩

theorem omegaFiniteFreeResponse_constant
    (vs : List (OmegaNode TreeN.zero)) (a : QStar) :
    OmegaFiniteFreeResponse vs (fun _ => a) (fun _ => a) 𝟘 := by
  refine ⟨?_, (omegaConstant_global_free_minimal a).1, ?_⟩
  · intro v _
    rfl
  · intro V M _ hBound
    exact omegaEnergyBound_nonneg TreeN.zero V M hBound

theorem omegaFiniteFreeResponse_constant_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E a : QStar)
    (ha : ∀ v, InL v vs → g v = a)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    U = (fun _ => a) ∧ E = 𝟘 := by
  have hConst : OmegaFiniteFreeResponse vs g (fun _ => a) 𝟘 := by
    refine ⟨?_, (omegaConstant_global_free_minimal a).1, ?_⟩
    · intro v hv
      exact (ha v hv).symm
    · intro V M _ hBound
      exact omegaEnergyBound_nonneg TreeN.zero V M hBound
  exact omegaFiniteFreeResponse_unique vs hne g U (fun _ => a)
    E 𝟘 hU hConst

end Rootless
end LocalStar
