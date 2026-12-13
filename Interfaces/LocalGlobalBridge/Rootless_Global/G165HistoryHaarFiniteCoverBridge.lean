import Rootless_Global.G154HistoryHaarProgress
import Rootless_Global.G163FiniteGradientHaarCover

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- The nonzero, order-sensitive local-R historical skew pairing is
realized on two actual global primitive Ω-free responses. Both responses
admit finite duplicate-free primitive Haar covers. Neither a canonical
orientation nor a reconstruction of historical skew from the reduced
endresponse is asserted; the finite chart labels are explicit inputs. -/
theorem omegaHistorySkew_globalResponses_have_haar_covers {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j)
    {i j : Child b} (hij : i ≠ j) :
    ∃ U W vs ws E F, ∃ CU CW : OmegaHaarFiniteCover,
      InL v vs ∧ InL v ws ∧
      OmegaFiniteFreeResponse vs U U E ∧
      OmegaFiniteFreeResponse ws W W F ∧
      (∀ e, ¬ InL e (omegaHaarForestEdges CU.stars) →
        omegaEdgeDrop TreeN.zero U e = 𝟘) ∧
      (∀ e, ¬ InL e (omegaHaarForestEdges CW.stars) →
        omegaEdgeDrop TreeN.zero W e = 𝟘) ∧
      omegaHistoryChartSkew v label i j U W = 𝟙 ∧
      omegaHistoryChartSkew v label j i U W = -𝟙 := by
  obtain ⟨U, W, vs, ws, E, F, hv, hw, hU, hW, hpos, hneg⟩ :=
    omegaHistoryChartSkew_globalResponses_witness v label hinj hij
  have hFU : omegaFiniteGradient TreeN.zero U :=
    omegaPrimitiveFreeResponse_finiteGradient_direct v vs U U E hU
  have hFW : omegaFiniteGradient TreeN.zero W :=
    omegaPrimitiveFreeResponse_finiteGradient_direct v ws W W F hW
  obtain ⟨CU, hCU⟩ := omegaFiniteGradient_has_haar_cover U hFU
  obtain ⟨CW, hCW⟩ := omegaFiniteGradient_has_haar_cover W hFW
  exact ⟨U, W, vs, ws, E, F, CU, CW,
    hv, hw, hU, hW, hCU, hCW, hpos, hneg⟩

end Rootless
end LocalStar
