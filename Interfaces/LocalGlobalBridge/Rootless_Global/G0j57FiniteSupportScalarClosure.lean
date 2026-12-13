import Rootless_Global.G0j56EdgeGradientFamilyClosure
import TreeAnalysis.LiftingPrinciples

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteListLimitSelection
    {α : Type} [DecidableEq α]
    (S : List α)
    (P : α → TreeR QStar → Prop)
    (h : ∀ e : α, InL e S → ∃ x : TreeR QStar, P e x) :
    ∃ g : α → TreeR QStar,
      (∀ e, InL e S → P e (g e)) ∧
      (∀ e, ¬ InL e S → g e = 𝟘) := by
  suffices ∀ T : List α,
      (∀ e : α, InL e T → ∃ x : TreeR QStar, P e x) →
      ∃ g : α → TreeR QStar,
        (∀ e, InL e T → P e (g e)) ∧
        (∀ e, ¬ InL e T → g e = 𝟘) from this S h
  intro T
  induction T with
  | nil =>
      intro _
      refine ⟨fun _ => 𝟘, ?_, ?_⟩
      · intro e he
        exact he.elim
      · intro _ _
        rfl
  | cons a s ih =>
      intro hcons
      have hs : ∀ e : α, InL e s → ∃ x : TreeR QStar, P e x := by
        intro e he
        exact hcons e (Or.inr he)
      obtain ⟨g, hg, hg0⟩ := ih hs
      obtain ⟨x, hx⟩ := hcons a (Or.inl rfl)
      refine ⟨fun e => if e = a then x else g e, ?_, ?_⟩
      · intro e he
        match decEq e a with
        | isTrue hEq =>
            change P e (if e = a then x else g e)
            rw [ite_eq_left hEq, hEq]
            exact hx
        | isFalse hNe =>
            change P e (if e = a then x else g e)
            rw [ite_eq_right hNe]
            have ht : InL e s := by
              cases he with
              | inl hEq => exact (hNe hEq).elim
              | inr ht => exact ht
            exact hg e ht
      · intro e he
        match decEq e a with
        | isTrue hEq =>
            exact (he (Or.inl hEq)).elim
        | isFalse hNe =>
            change (if e = a then x else g e) = 𝟘
            rw [ite_eq_right hNe]
            exact hg0 e (fun hIn => he (Or.inr hIn))

theorem omegaPinnedRealFiniteSupport_gradientExists_of_scalarLimits
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (S : List (OmegaOrientedEdge TreeN.zero))
    (hS : ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      ¬ InL e S → omegaRealEdgeDrop (V n).potential e = 𝟘)
    (hEach : ∀ e : OmegaOrientedEdge TreeN.zero, InL e S →
      ∃ x : TreeR QStar,
        TreeR.ConvergesTo
          (fun n => omegaRealEdgeDrop (V n).potential e) x) :
    OmegaPinnedRealEdgewiseGradientLimitExists V := by
  let P : OmegaOrientedEdge TreeN.zero → TreeR QStar → Prop :=
    fun e x => TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (V n).potential e) x
  obtain ⟨g, hg, hg0⟩ := omegaFiniteListLimitSelection S P hEach
  refine ⟨g, ?_⟩
  intro e
  cases hmem : memB e S with
  | true =>
      exact hg e ((memB_iff e S).mp hmem)
  | false =>
      have he : ¬ InL e S := (memB_false_iff e S).mp hmem
      have hZero :
          (fun n => omegaRealEdgeDrop (V n).potential e) =
          (fun _ : TreeN => (𝟘 : TreeR QStar)) := by
        funext n
        exact hS n e he
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeDrop (V n).potential e) (g e)
      rw [hg0 e he, hZero]
      exact omegaRealConverges_constant 𝟘

theorem omegaPinnedRealEnergyCauchy_finiteSupport_gradientExists_of_cauchyApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hApprox : TreeR.CauchyApprox QStar) :
    OmegaPinnedRealEdgewiseGradientLimitExists V := by
  obtain ⟨S, hS⟩ := hSupport
  apply omegaPinnedRealFiniteSupport_gradientExists_of_scalarLimits V S hS
  intro e _
  exact omegaPinnedRealEnergyCauchy_eachEdge_limit_of_cauchyApprox
    V μ hCauchy hApprox e

theorem omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_cauchyApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hApprox : TreeR.CauchyApprox QStar) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L := by
  exact (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists
    V μ hCauchy).mpr
      (omegaPinnedRealEnergyCauchy_finiteSupport_gradientExists_of_cauchyApprox
        V μ hCauchy hSupport hApprox)

theorem omegaPinnedRealEnergyCauchy_finiteSupport_strongFiniteExists_of_cauchyApprox
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hApprox : TreeR.CauchyApprox QStar) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L ∧ OmegaPinnedRealFiniteGradient L := by
  obtain ⟨L, hL⟩ :=
    omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_cauchyApprox
      V μ hCauchy hSupport hApprox
  refine ⟨L, hL, ?_⟩
  exact omegaPinnedRealUniformFiniteGradient_limit_finiteGradient
    V L hSupport (omegaPinnedRealStrongConverges_edgewise V L hL)

theorem omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_scalarComplete
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (μ : TreeN → TreeN)
    (hCauchy : OmegaPinnedRealEnergyCauchy V μ)
    (hSupport : OmegaPinnedRealUniformFiniteGradient V)
    (hComplete : TreeR.UnrestrictedCompleteness QStar) :
    ∃ L : OmegaPinnedRealEnergyCarrier anchor,
      OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEnergyCauchy_finiteSupport_strongExists_of_cauchyApprox
    V μ hCauchy hSupport (TreeR.cauchyApprox_of_complete hComplete)

end Rootless
end LocalStar
