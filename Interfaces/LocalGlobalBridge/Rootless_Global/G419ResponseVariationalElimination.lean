import Rootless_Global.G0j13IntrinsicEnergyResponse
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G114IndependentFluxBilinearity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteFreeResponse_refine_own_trace
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse ws U U E := by
  refine ⟨fun _ _ => rfl, hU.2.1, ?_⟩
  intro V M hV hM
  apply hU.2.2 V M _ hM
  intro v hv
  exact (hV v (hsub v hv)).trans (hU.1 v hv)

theorem omegaFiniteFreeResponse_refinement_gap
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g k U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hgk : ∀ v, InL v vs → g v = k v)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws k V M) : E ≤ M := by
  apply hU.2.2 V M _ hV.2.1
  intro v hv
  exact (hV.1 v (hsub v hv)).trans (hgk v hv).symm

theorem omegaFiniteFreeResponse_refinement_eq_iff
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs) (hsub : ∀ v, InL v vs → InL v ws)
    (g k U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hgk : ∀ v, InL v vs → g v = k v)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws k V M) :
    E = M ↔ ∀ v, InL v ws → U v = k v := by
  constructor
  · intro he
    have hVs : OmegaFiniteFreeResponse vs g V M := by
      refine ⟨fun v hv => (hV.1 v (hsub v hv)).trans (hgk v hv).symm, hV.2.1, ?_⟩
      intro W B hW hB
      rw [← he]
      exact hU.2.2 W B hW hB
    have huv := omegaFiniteFreeResponse_unique_potential vs hne g U V E M hU hVs
    rw [huv]
    exact hV.1
  · intro htrace
    exact TOField.le_antisymm
      (omegaFiniteFreeResponse_refinement_gap vs ws hsub g k U V E M hgk hU hV)
      (hV.2.2 U E htrace hU.2.1)

theorem omegaFiniteFreeEnergy_elimination_attained
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E) :
    (∃ k, (∀ v, InL v vs → g v = k v) ∧ OmegaFiniteFreeEnergy ws k E) ∧
    ∀ k M, (∀ v, InL v vs → g v = k v) → OmegaFiniteFreeEnergy ws k M → E ≤ M := by
  obtain ⟨U,hU⟩ := hE
  constructor
  · exact ⟨U, fun v hv => (hU.1 v hv).symm,
      U, omegaFiniteFreeResponse_refine_own_trace vs ws hsub g U E hU⟩
  · intro k M hgk hM
    obtain ⟨V,hV⟩ := hM
    exact omegaFiniteFreeResponse_refinement_gap vs ws hsub g k U V E M hgk hU hV

theorem omegaFiniteFreeResponse_refinement_path
    (vs ws ts : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsw : ∀ v, InL v vs → InL v ws) (hwt : ∀ v, InL v ws → InL v ts)
    (g U V W : OmegaNode TreeN.zero → QStar) (E M B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws U V M)
    (hW : OmegaFiniteFreeResponse ts V W B) : U = V ∧ V = W ∧ E = M ∧ M = B := by
  obtain ⟨v,hv⟩ := hne
  have hw : ∃ v, InL v ws := ⟨v,hsw v hv⟩
  have ht : ∃ v, InL v ts := ⟨v,hwt v (hsw v hv)⟩
  have hUV := omegaFiniteFreeResponse_unique ws hw U U V E M
    (omegaFiniteFreeResponse_refine_own_trace vs ws hsw g U E hU) hV
  have hVW := omegaFiniteFreeResponse_unique ts ht V V W M B
    (omegaFiniteFreeResponse_refine_own_trace ws ts hwt U V M hV) hW
  exact ⟨hUV.1,hVW.1,hUV.2,hVW.2⟩


theorem omegaComputedDtN_refinement_eq_iff (a : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g k : OmegaNode TreeN.zero → QStar) (hgk : ∀ v, InL v vs → g v = k v) :
    omegaIndependentBoundaryCurrentValue a vs ha g g =
      omegaIndependentBoundaryCurrentValue a ws (hsub a ha) k k ↔
    ∀ v, InL v ws → (omegaFiniteFreeResponse_solve_data a vs ha g).1 v = k v := by
  let U := omegaFiniteFreeResponse_solve_data a vs ha g
  let V := omegaFiniteFreeResponse_solve_data a ws (hsub a ha) k
  have hU := omegaFiniteFreeResponse_solve_data_correct a vs ha g
  have hV := omegaFiniteFreeResponse_solve_data_correct a ws (hsub a ha) k
  rw [omegaIndependentFlux_self_energy a vs ha g U.1 U.2.1 _ hU
      (omegaIndependentBoundaryCurrentValue_correct a vs ha g g),
    omegaIndependentFlux_self_energy a ws (hsub a ha) k V.1 V.2.1 _ hV
      (omegaIndependentBoundaryCurrentValue_correct a ws (hsub a ha) k k)]
  exact omegaFiniteFreeResponse_refinement_eq_iff vs ws ⟨a,ha⟩ hsub g k U.1 V.1 U.2.1 V.2.1 hgk hU hV

theorem omegaComputedDtN_elimination_attained (a : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (hsub : ∀ v, InL v vs → InL v ws) (g : OmegaNode TreeN.zero → QStar) :
    let U := (omegaFiniteFreeResponse_solve_data a vs ha g).1
    omegaIndependentBoundaryCurrentValue a vs ha g g =
      omegaIndependentBoundaryCurrentValue a ws (hsub a ha) U U ∧
    ∀ k, (∀ v, InL v vs → g v = k v) →
      omegaIndependentBoundaryCurrentValue a vs ha g g ≤
        omegaIndependentBoundaryCurrentValue a ws (hsub a ha) k k := by
  let S := omegaFiniteFreeResponse_solve_data a vs ha g
  have hS := omegaFiniteFreeResponse_solve_data_correct a vs ha g
  constructor
  · exact (omegaComputedDtN_refinement_eq_iff a vs ws ha hsub g S.1
      (fun v hv => (hS.1 v hv).symm)).mpr (fun _ _ => rfl)
  · intro k hk
    let T := omegaFiniteFreeResponse_solve_data a ws (hsub a ha) k
    have hT := omegaFiniteFreeResponse_solve_data_correct a ws (hsub a ha) k
    rw [omegaIndependentFlux_self_energy a vs ha g S.1 S.2.1 _ hS
        (omegaIndependentBoundaryCurrentValue_correct a vs ha g g),
      omegaIndependentFlux_self_energy a ws (hsub a ha) k T.1 T.2.1 _ hT
        (omegaIndependentBoundaryCurrentValue_correct a ws (hsub a ha) k k)]
    exact omegaFiniteFreeResponse_refinement_gap vs ws hsub g k S.1 T.1 S.2.1 T.2.1 hk hS hT

end Rootless
end LocalStar
