import Rootless_Global.G0j27NestedEnergyGapBridge
import Rootless_Global.G0j24ExteriorEnergyVisibility

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaExactPrimitiveEnergy (axis : TreeN)
    (U : OmegaNode axis → QStar) (E : QStar) : Prop :=
  omegaEnergyBound axis U E ∧
    ∀ M : QStar, omegaEnergyBound axis U M → E ≤ M

theorem omegaExactPrimitiveEnergy_of_support (axis : TreeN)
    (U : OmegaNode axis → QStar) (S : List (OmegaOrientedEdge axis))
    (hS : ∀ e, ¬ InL e S → omegaEdgeDrop axis U e = 𝟘) :
    OmegaExactPrimitiveEnergy axis U
      (omegaEnergyOn axis U (FTree.dedupL S)) := by
  constructor
  · exact omegaFiniteGradient_energyBound axis U S hS
  · intro M hM
    exact hM (FTree.dedupL S) (FTree.nodup_dedupL S)

theorem omegaExactPrimitiveEnergy_unique (axis : TreeN)
    (U : OmegaNode axis → QStar) (E F : QStar)
    (hE : OmegaExactPrimitiveEnergy axis U E)
    (hF : OmegaExactPrimitiveEnergy axis U F) : E = F :=
  TOField.le_antisymm (hE.2 F hF.1) (hF.2 E hE.1)

theorem omegaFiniteGradient_exactPrimitiveEnergy_exists (axis : TreeN)
    (U : OmegaNode axis → QStar)
    (hU : omegaFiniteGradient axis U) :
    ∃ E : QStar, OmegaExactPrimitiveEnergy axis U E := by
  obtain ⟨S, hS⟩ := hU
  exact ⟨omegaEnergyOn axis U (FTree.dedupL S),
    omegaExactPrimitiveEnergy_of_support axis U S hS⟩

theorem omegaFiniteGradient_add (axis : TreeN)
    (U V : OmegaNode axis → QStar)
    (hU : omegaFiniteGradient axis U)
    (hV : omegaFiniteGradient axis V) :
    omegaFiniteGradient axis (fun v => U v + V v) := by
  obtain ⟨S, hS⟩ := hU
  obtain ⟨T, hT⟩ := hV
  refine ⟨appL S T, ?_⟩
  intro e he
  have heS : ¬ InL e S := by
    intro hs
    exact he (inL_appL_left T hs)
  have heT : ¬ InL e T := by
    intro ht
    exact he (inL_appL_right S ht)
  rw [omegaEdgeDrop_add_potentials, hS e heS, hT e heT, zero_add]

theorem omegaFiniteGradient_scale (axis : TreeN)
    (k : QStar) (U : OmegaNode axis → QStar)
    (hU : omegaFiniteGradient axis U) :
    omegaFiniteGradient axis (omegaScale axis k U) := by
  obtain ⟨S, hS⟩ := hU
  refine ⟨S, ?_⟩
  intro e he
  rw [omegaEdgeDrop_scale, hS e he, mul_zero]

theorem omegaFiniteGradient_neg (axis : TreeN)
    (U : OmegaNode axis → QStar)
    (hU : omegaFiniteGradient axis U) :
    omegaFiniteGradient axis (fun v => -U v) := by
  have hfun : (fun v => -U v) = omegaScale axis (-𝟙) U := by
    funext v
    change -U v = (-𝟙) * U v
    rw [neg_mul, one_mul]
  rw [hfun]
  exact omegaFiniteGradient_scale axis (-𝟙) U hU

theorem omegaFiniteGradient_sub (axis : TreeN)
    (U V : OmegaNode axis → QStar)
    (hU : omegaFiniteGradient axis U)
    (hV : omegaFiniteGradient axis V) :
    omegaFiniteGradient axis (fun v => U v + -V v) :=
  omegaFiniteGradient_add axis U (fun v => -V v) hU
    (omegaFiniteGradient_neg axis V hV)

theorem omegaFiniteFreeResponse_exactPrimitiveEnergy_chart
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    OmegaExactPrimitiveEnergy TreeN.zero U E := by
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let T := FTree.hull C.terminals
  let L := mapL (omegaChartOrientedEdge C) T.edges
  have hp := (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).1
  have hE := (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  have hChart : omegaEnergyOn TreeN.zero
      (omegaChartFreePotential C f) L = omegaChartFreeEnergy C f := by
    exact omegaChartOuterCertificate_energy_eq C T f (omegaChartCutCertificate C f)
  have hExactOn : omegaEnergyOn TreeN.zero U L = E := by
    calc
      omegaEnergyOn TreeN.zero U L =
          omegaEnergyOn TreeN.zero (omegaChartFreePotential C f) L :=
        congrArg (fun W => omegaEnergyOn TreeN.zero W L) hp
      _ = omegaChartFreeEnergy C f := hChart
      _ = E := hE.symm
  refine ⟨hU.2.1, ?_⟩
  intro M hM
  calc
    E = omegaEnergyOn TreeN.zero U L := hExactOn.symm
    _ ≤ M := hM L (omegaChartOrientedEdges_nodup C T)

theorem omegaFiniteFreeResponse_exactPrimitiveEnergy
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaExactPrimitiveEnergy TreeN.zero U E := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  exact omegaFiniteFreeResponse_exactPrimitiveEnergy_chart vs hne g U E hU C hcover

theorem omegaFiniteFreeResponse_difference_exact_exists
    (vs ws : List (OmegaNode TreeN.zero))
    (hneS : ∃ v, InL v vs)
    (hneT : ∃ v, InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F) :
    ∃ G : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero (fun v => V v + -U v) G := by
  have hgradU := omegaFiniteFreeResponse_global_finiteGradient vs hneS g U E hU
  have hgradV := omegaFiniteFreeResponse_global_finiteGradient ws hneT h V F hV
  exact omegaFiniteGradient_exactPrimitiveEnergy_exists TreeN.zero
    (fun v => V v + -U v)
    (omegaFiniteGradient_sub TreeN.zero V U hgradV hgradU)

end Rootless
end LocalStar
