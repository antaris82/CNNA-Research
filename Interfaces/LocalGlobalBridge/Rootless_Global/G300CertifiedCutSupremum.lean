import Rootless_Global.G299DerivedBalancedCompletion
import Rootless_Global.G297MatchedExactEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaEnergyOn_le_cut_add_tail
    (U : OmegaNode TreeN.zero → QStar)
    (A F : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (hF : NodupL F)
    (r : QStar) (hr : OmegaPrimitiveExteriorBound U A r) :
    omegaEnergyOn TreeN.zero U F ≤ omegaEnergyOn TreeN.zero U A + r := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  let G := FTree.dedupL (appL A F)
  have hG : NodupL G := FTree.nodup_dedupL _
  have hAG : ∀ e, InL e A → InL e G := by
    intro e he
    exact (FTree.mem_dedupL _ e).mpr (inL_appL_left F he)
  have hFG : ∀ e, InL e F → InL e G := by
    intro e he
    exact (FTree.mem_dedupL _ e).mpr (inL_appL_right A he)
  have hFGsum : omegaEnergyOn TreeN.zero U F ≤ omegaEnergyOn TreeN.zero U G := by
    unfold omegaEnergyOn
    apply sectorSum_le_cover F G _ hF hG
    · intro e
      exact mul_self_nonneg (omegaEdgeDrop TreeN.zero U e)
    · intro e he hn
      exact (hn (hFG e he)).elim
  have hext := omegaSectorExterior_sum U A G hA hG hAG
  have htail := hr G hG
  rw [hext] at htail
  have h := add_le_add_right (omegaEnergyOn TreeN.zero U A) htail
  rw [add_assoc, neg_add_cancel, add_zero, add_comm r] at h
  exact le_trans hFGsum h

def omegaCertifiedCutEnergySupData
    (U : OmegaNode TreeN.zero → QStar) (C : OmegaCertifiedCut U) :
    TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) where
  u := fun k => omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k)) + eps k
  s := fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k)))
  mem := by
    intro k
    refine ⟨C.cuts (C.modulus k), C.nodup (C.modulus k), ?_⟩
    exact (omegaRealEnergyOn_ofQ U _).symm
  upper := by
    intro k x hx
    obtain ⟨F, hF, rfl⟩ := hx
    rw [omegaRealEnergyOn_ofQ]
    exact TreeR.ofQ_le_ofQ
      (omegaEnergyOn_le_cut_add_tail U (C.cuts (C.modulus k)) F
        (C.nodup (C.modulus k)) hF (eps k) (C.tail k))
  approx := by
    intro k
    rw [TreeR.ofQ_add]
    exact TreeR.le_refl _

theorem omegaCertifiedCutEnergy_isLUB
    (U : OmegaNode TreeN.zero → QStar) (C : OmegaCertifiedCut U) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v)))
      (omegaCertifiedCutEnergySupData U C).sup :=
  (omegaCertifiedCutEnergySupData U C).isLUB

theorem omegaCertifiedCutEnergy_independent
    (U : OmegaNode TreeN.zero → QStar) (C D : OmegaCertifiedCut U) :
    (omegaCertifiedCutEnergySupData U C).sup =
      (omegaCertifiedCutEnergySupData U D).sup :=
  TreeR.lub_unique (omegaCertifiedCutEnergy_isLUB U C) (omegaCertifiedCutEnergy_isLUB U D)

def omegaBalancedSideEnergySupData
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) :
    TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude v))) :=
  omegaCertifiedCutEnergySupData _ (omegaBalancedSideDerivedCut b z label hl amplitude)

theorem omegaCertifiedCutEnergy_pinned_isLUB
    (U : OmegaNode TreeN.zero → QStar) (C : OmegaCertifiedCut U)
    (a : OmegaNode TreeN.zero) (hU : omegaBoundedEnergy TreeN.zero U) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaPinnedRationalPotential a U hU).potential)
      (omegaCertifiedCutEnergySupData U C).sup := by
  have h := omegaCertifiedCutEnergy_isLUB U C
  constructor
  · intro x hx
    obtain ⟨F, hF, he⟩ := hx
    apply h.1 x
    refine ⟨F, hF, ?_⟩
    change x = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F at he
    rw [omegaRealEnergyOn_shift] at he
    exact he
  · intro y hy
    apply h.2 y
    intro x hx
    obtain ⟨F, hF, he⟩ := hx
    apply hy x
    refine ⟨F, hF, ?_⟩
    change x = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F
    rw [omegaRealEnergyOn_shift]
    exact he

theorem omegaCertifiedCutEnergy_samples_converge
    (U : OmegaNode TreeN.zero → QStar) (C : OmegaCertifiedCut U) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k))))
      (omegaCertifiedCutEnergySupData U C).sup := by
  intro k
  refine ⟨k, ?_⟩
  intro n hn
  let D := omegaCertifiedCutEnergySupData U C
  have hlow : D.s n ≤ D.sup := D.le_sup (D.mem n)
  have heps : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.ofQ_le_ofQ (eps_nonneg k)
  have hfirst : D.s n ≤ D.sup + TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.le_trans hlow (by
      have h := TreeR.add_le_add_left D.sup heps
      rw [add_zero] at h
      exact h)
  have hupper : D.sup ≤ TreeR.ofQ (D.u n) := D.sup_least (D.upper n)
  have happrox : TreeR.ofQ (D.u n) ≤ D.s n + TreeR.ofQ (eps (K := QStar) n) := D.approx n
  have hprecision := TreeR.ofQ_le_ofQ (eps_le_eps hn : eps (K := QStar) n ≤ eps k)
  have hsecond := TreeR.le_trans (TreeR.le_trans hupper happrox)
    (TreeR.add_le_add_left (D.s n) hprecision)
  exact ⟨hfirst, hsecond⟩

def omegaMatchedSideCertifiedCut
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) : OmegaCertifiedCut
      (omegaMatchedSidePotential (TreeN.succ b) z label amplitude) where
  cuts := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b))
  nodup := omegaSectorEdgeCut_nodup _ _ _
  nested := omegaSectorEdgeCut_nested _ _ _
  modulus := omegaMatchedSideTailModulus b z label hl amplitude
  tail := omegaMatchedSide_tail_modulus b z label hl amplitude

theorem omegaMatchedSide_constructedEnergy_eq_total
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (a : OmegaNode TreeN.zero) :
    (omegaCertifiedCutEnergySupData
      (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaMatchedSideCertifiedCut b z label hl amplitude)).sup =
    TreeR.ofQ (omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude) := by
  exact TreeR.lub_unique
    (omegaCertifiedCutEnergy_pinned_isLUB _ _ a
      ⟨_, omegaMatchedSide_global_energy_bound b z label hl amplitude⟩)
    (omegaMatchedSide_exact_global_energy b z label hl amplitude a)

end Rootless
end LocalStar
