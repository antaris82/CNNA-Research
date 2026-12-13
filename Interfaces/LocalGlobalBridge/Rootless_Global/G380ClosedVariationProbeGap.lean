import Rootless_Global.G379RealFiniteProbePolarization
import Rootless_Global.G353IntrinsicVariationalPrinciple
import Rootless_Global.G303BalancedEnergyFormula

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealEnergyOn_cover_le (U : OmegaNode TreeN.zero → TreeR QStar)
    (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (hsub : ∀ e, InL e F → InL e G) :
    omegaRealEnergyOn U F ≤ omegaRealEnergyOn U G := by
  unfold omegaRealEnergyOn
  exact SComplex.sumRL_le_of_subset hF hG hsub (fun e _ => omegaRealEdgeCost_nonneg U e)

theorem omegaRealDenseVariation_probeGap
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V)
    (G H : List (OmegaOrientedEdge TreeN.zero)) (hG : NodupL G) (hH : NodupL H) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      (∀ e, InL e G → InL e F) ∧ (∀ e, InL e H → InL e F) ∧
      TreeR.ofQ (omegaEnergyOn TreeN.zero U G) + omegaRealEnergyOn V H ≤
        omegaRealEnergyOn (fun x => TreeR.ofQ (U x) + V x) F + TreeR.ofQ (eps (K := QStar) k) := by
  have hm := hM [] (by trivial)
  change (𝟘 : QStar) ≤ M at hm
  let l := TreeN.succ k
  obtain ⟨i,hi⟩ := omegaRational_scaled_eps M hm l
  let r : QStar := eps i
  let s : QStar := inv r
  have hr : 𝟘 < r := eps_pos i
  have hs : 𝟘 < s := inv_pos hr
  have hrs : r * s = 𝟙 := mul_inv_self (ne_zero_of_pos hr)
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps s (le_of_lt hs) l
  obtain ⟨Z,hZ,hErr⟩ := hV j
  obtain ⟨moves,hmoves,hZeq⟩ := hZ
  let S := omegaIntrinsicMoveEdges moves
  let F := FTree.dedupL (appL G (appL H S))
  have hF : NodupL F := FTree.nodup_dedupL _
  have hGF : ∀ e, InL e G → InL e F := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_left (appL H S) he)
  have hHF : ∀ e, InL e H → InL e F := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_right G (inL_appL_left S he))
  have hCover : ∀ m, InL m moves → ∀ e,
      InL e (omegaCoMovingCenterEdges m.vertex m.children) → InL e F := by
    intro m hm e he
    exact (FTree.mem_dedupL _ e).mpr (inL_appL_right G (inL_appL_right H
      (omegaIntrinsicMoveEdges_cover moves m hm e he)))
  have hKM : ∀ m, InL m moves → omegaSelectedNodeKirchhoff U m.vertex m.children := by
    intro m hm
    rw [(hmoves m hm).2]
    exact hK m.vertex (hmoves m hm).1
  let A : OmegaNode TreeN.zero → TreeR QStar := fun x => TreeR.ofQ (U x)
  let B : OmegaNode TreeN.zero → TreeR QStar := fun x => TreeR.ofQ (Z x)
  let D : OmegaNode TreeN.zero → TreeR QStar := fun x => V x + -B x
  have hCross : omegaRealPrimitiveCross F A B = 𝟘 := by
    change omegaRealPrimitiveCross F (fun x => TreeR.ofQ (U x)) (fun x => TreeR.ofQ (Z x)) = 𝟘
    rw [omegaRealPrimitiveCross_ofQ, hZeq,
      omegaFiniteCoMoving_cross_zero U moves F hF hKM hCover, TreeR.ofQ_zero]
  have hvEq : V = fun x => D x + B x := by
    funext x
    exact (LocalStar.sub_add_cancel' (V x) (B x)).symm
  have hCV : omegaRealPrimitiveCross F A V = omegaRealPrimitiveCross F A D := by
    calc
      omegaRealPrimitiveCross F A V = omegaRealPrimitiveCross F A (fun x => D x + B x) :=
        congrArg (omegaRealPrimitiveCross F A) hvEq
      _ = omegaRealPrimitiveCross F A D := by
        rw [omegaRealPrimitiveCross_add_right, hCross, add_zero]
  have hBudget := omegaRealPrimitiveCross_lower_budget F A D (TreeR.ofQ r) (TreeR.ofQ s)
    (TreeR.ofQ_le_ofQ (le_of_lt hr)) (by rw [← TreeR.ofQ_mul, hrs, TreeR.ofQ_one])
  have hA : omegaRealEnergyOn A F ≤ TreeR.ofQ M := by
    change omegaRealEnergyOn (fun x => TreeR.ofQ (U x)) F ≤ _
    rw [omegaRealEnergyOn_ofQ]
    exact TreeR.ofQ_le_ofQ (hM F hF)
  have hd : omegaRealEnergyOn D F ≤ TreeR.ofQ (eps (K := QStar) j) := hErr F hF
  have hB₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hr)) hA
  have hB₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hs)) hd
  rw [← TreeR.ofQ_mul] at hB₁ hB₂
  have hB₁' : TreeR.ofQ (r * M) ≤ TreeR.ofQ (eps (K := QStar) l) :=
    TreeR.ofQ_le_ofQ (by rw [mul_comm]; exact hi)
  have hB₂' : TreeR.ofQ (s * eps j) ≤ TreeR.ofQ (eps (K := QStar) l) := TreeR.ofQ_le_ofQ hj
  have hsmall := TreeR.add_le_add (TreeR.le_trans hB₁ hB₁') (TreeR.le_trans hB₂ hB₂')
  rw [← TreeR.ofQ_add, eps_succ_add] at hsmall
  have hnonneg := TreeR.le_trans hBudget (TreeR.add_le_add_right
    (omegaRealTwo * omegaRealPrimitiveCross F A D) hsmall)
  rw [← hCV] at hnonneg
  have hgap := TreeR.add_le_add_left (omegaRealEnergyOn A F + omegaRealEnergyOn V F) hnonneg
  rw [add_zero, add_comm (TreeR.ofQ (eps (K := QStar) k)), ← add_assoc,
    ← omegaRealEnergyOn_polarize F A V] at hgap
  have hAG : TreeR.ofQ (omegaEnergyOn TreeN.zero U G) ≤ omegaRealEnergyOn A F := by
    rw [← omegaRealEnergyOn_ofQ U G]
    exact omegaRealEnergyOn_cover_le A G F hG hF hGF
  exact ⟨F,hF,hGF,hHF,TreeR.le_trans
    (TreeR.add_le_add hAG (omegaRealEnergyOn_cover_le V H F hH hF hHF)) hgap⟩

theorem omegaBalancedSide_denseVariation_probeGap
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => amplitude c.idx) = 𝟘)
    (root : OmegaNode TreeN.zero) (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (H : List (OmegaOrientedEdge TreeN.zero)) (hH : NodupL H) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      (omegaBalancedSideEnergySupData b z label hl amplitude).sup + omegaRealEnergyOn V H ≤
        omegaRealEnergyOn (fun x => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label amplitude x) + V x) F +
          TreeR.ofQ (eps (K := QStar) k) := by
  let U := omegaBalancedSidePotential (TreeN.succ b) z label amplitude
  let D := omegaBalancedSideEnergySupData b z label hl amplitude
  let l := TreeN.succ k
  obtain ⟨G,hG,hmem⟩ := D.mem (TreeN.succ (TreeN.succ l))
  have hcore := D.sup_approx l
  rw [hmem, omegaRealEnergyOn_ofQ] at hcore
  let M := omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude *
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙
  have hM : omegaEnergyBound TreeN.zero U M :=
    omegaBalancedSide_derived_global_energy b z label hl amplitude
  obtain ⟨F,hF,_,_,hgap⟩ := omegaRealDenseVariation_probeGap root _ U V M hM
    (fun v _ => omegaBalancedSide_selectedNodeKirchhoff (TreeN.succ b) z label amplitude hbal v)
    hV G H hG hH l
  refine ⟨F,hF,?_⟩
  have hb := TreeR.add_le_add_right (omegaRealEnergyOn V H) hcore
  rw [add_right_comm] at hb
  have hg := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) l)) hgap
  rw [add_assoc (omegaRealEnergyOn (fun x => TreeR.ofQ (U x) + V x) F), ← TreeR.ofQ_add,
    eps_succ_add] at hg
  exact TreeR.le_trans hb hg

end Rootless
end LocalStar
