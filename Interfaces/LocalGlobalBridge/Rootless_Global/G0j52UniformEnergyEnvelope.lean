import Rootless_Global.G0j51UniformFiniteGradientClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSum_filter_partition {α : Type}
    (p : α → Bool) (F : List α) (f : α → TreeR QStar) :
    SComplex.sumRL F f =
      SComplex.sumRL (filterL p F) f +
      SComplex.sumRL (filterL (fun x => !p x) F) f := by
  induction F with
  | nil =>
      change (𝟘 : TreeR QStar) = 𝟘 + 𝟘
      exact (zero_add _).symm
  | cons e es ih =>
      cases hp : p e with
      | true =>
          have hn : (!p e) = false := by rw [hp]; rfl
          rw [SComplex.sumRL_cons e es f,
            SComplex.filterL_cons_true es hp, SComplex.filterL_cons_false es hn,
            SComplex.sumRL_cons e (filterL p es) f, ih]
          exact (add_assoc _ _ _).symm
      | false =>
          have hn : (!p e) = true := by rw [hp]; rfl
          rw [SComplex.sumRL_cons e es f,
            SComplex.filterL_cons_false es hp, SComplex.filterL_cons_true es hn,
            SComplex.sumRL_cons e (filterL (fun x => !p x) es) f, ih]
          exact add_left_comm _ _ _

theorem omegaRealEnergyOn_le_core_add_envelope
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (H F : List (OmegaOrientedEdge TreeN.zero))
    (hH : NodupL H) (hF : NodupL F)
    (hM : ∀ e, omegaRealEdgeCost W e ≤ M e) :
    omegaRealEnergyOn W F ≤ omegaRealEnergyOn W H +
      SComplex.sumRL (filterL (fun e => !memB e H) F) M := by
  let I := filterL (fun e => memB e H) F
  let O := filterL (fun e => !memB e H) F
  have hI : NodupL I := nodup_filterL _ hF
  have hsubset : ∀ e, InL e I → InL e H := by
    intro e he
    exact (memB_iff e H).mp ((inL_filterL_iff _ e F).mp he).2
  have hinside : SComplex.sumRL I (omegaRealEdgeCost W) ≤
      SComplex.sumRL H (omegaRealEdgeCost W) :=
    SComplex.sumRL_le_of_subset hI hH hsubset
      (fun e _ => omegaRealEdgeCost_nonneg W e)
  have houtside : SComplex.sumRL O (omegaRealEdgeCost W) ≤
      SComplex.sumRL O M :=
    SComplex.sumRL_le O (fun e _ => hM e)
  have hbound := TreeR.add_le_add hinside houtside
  have hsplit := omegaRealSum_filter_partition (fun e => memB e H) F
    (omegaRealEdgeCost W)
  unfold omegaRealEnergyOn
  rw [hsplit]
  exact hbound

def OmegaRealEdgeEnvelopeTight
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ H : List (OmegaOrientedEdge TreeN.zero),
    NodupL H ∧
      ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
        SComplex.sumRL (filterL (fun e => !memB e H) F) M ≤
          TreeR.ofQ (eps (K := QStar) k)

theorem omegaRealEdgeEnvelopeTight_of_finiteSupport
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (S : List (OmegaOrientedEdge TreeN.zero))
    (hSupport : ∀ e, ¬ InL e S → M e = 𝟘) :
    OmegaRealEdgeEnvelopeTight M := by
  intro k
  let H := FTree.dedupL S
  refine ⟨H, FTree.nodup_dedupL S, ?_⟩
  intro F _
  have hZero : SComplex.sumRL
      (filterL (fun e => !memB e H) F) M = 𝟘 := by
    apply SComplex.sumRL_eq_zero
    intro e he
    apply hSupport e
    intro hS
    have hh : memB e H = true :=
      memB_true ((FTree.mem_dedupL S e).mpr hS)
    have hn : (!memB e H) = true :=
      ((inL_filterL_iff (fun x => !memB x H) e F).mp he).2
    rw [hh] at hn
    cases hn
  rw [hZero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)

def OmegaPinnedRealUniformTightEnergyEnvelope
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∃ M : OmegaOrientedEdge TreeN.zero → TreeR QStar,
    (∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeCost
        (fun v => L.potential v + -(V n).potential v) e ≤ M e) ∧
    OmegaRealEdgeEnvelopeTight M

theorem omegaPinnedRealTightEnergyEnvelope_uniformCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L) :
    OmegaPinnedRealUniformCoreDominates V L := by
  obtain ⟨M, hdom, htight⟩ := hEnvelope
  intro k
  obtain ⟨H, hH, htail⟩ := htight k
  refine ⟨H, hH, ?_⟩
  intro n F hF
  exact TreeR.le_trans
    (omegaRealEnergyOn_le_core_add_envelope
      (fun v => L.potential v + -(V n).potential v)
      M H F hH hF (hdom n))
    (TreeR.add_le_add_left
      (omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) H)
      (htail F hF))

theorem omegaPinnedRealEdgewise_tightEnvelope_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealEdgewise_uniformCore_strong V L hEdge
    (omegaPinnedRealTightEnergyEnvelope_uniformCore V L hEnvelope)

theorem omegaPinnedRealFiniteEnergy_tightEnvelope_strong
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hFinite : OmegaPinnedRealFiniteEdgeEnergyConverges V L)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L) :
    OmegaPinnedRealStrongConverges V L :=
  omegaPinnedRealFiniteEnergy_uniformCore_strong V L hFinite
    (omegaPinnedRealTightEnergyEnvelope_uniformCore V L hEnvelope)

theorem omegaPinnedRealTightEnergyEnvelope_strong_iff_finiteEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealFiniteEdgeEnergyConverges V L :=
  omegaPinnedRealUniformCore_strong_iff_finiteEnergy V L
    (omegaPinnedRealTightEnergyEnvelope_uniformCore V L hEnvelope)

theorem omegaPinnedRealTightEnergyEnvelope_strong_iff_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L) :
    OmegaPinnedRealStrongConverges V L ↔
      OmegaPinnedRealEdgewiseConverges V L := by
  constructor
  · exact omegaPinnedRealStrongConverges_edgewise V L
  · intro hEdge
    exact omegaPinnedRealEdgewise_tightEnvelope_strong V L hEdge hEnvelope

theorem omegaPinnedRealTightEnergyEnvelope_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (L : OmegaPinnedRealEnergyCarrier a)
    (hEnvelope : OmegaPinnedRealUniformTightEnergyEnvelope V L)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealUniformTightEnergyEnvelope
      (fun n => omegaPinnedRealRebase (V n) b)
      (omegaPinnedRealRebase L b) := by
  obtain ⟨M, hdom, htight⟩ := hEnvelope
  refine ⟨M, ?_, htight⟩
  intro n e
  have hEq := omegaPinnedRealRebase_difference_energyOn L (V n) b [e]
  rw [omegaRealEnergyOn_singleton, omegaRealEnergyOn_singleton] at hEq
  rw [hEq]
  exact hdom n e

end Rootless
end LocalStar
