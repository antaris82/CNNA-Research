import Rootless_Global.G380ClosedVariationProbeGap

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealPrimitiveCross_neg_right (F : List (OmegaOrientedEdge TreeN.zero))
    (A D : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealPrimitiveCross F A (fun x => -D x) = -omegaRealPrimitiveCross F A D := by
  unfold omegaRealPrimitiveCross
  rw [← SComplex.sumRL_neg]
  apply SComplex.sumRL_congr
  intro e _
  rw [omegaRealEdgeDrop_neg, mul_neg]

theorem omegaRealPrimitiveCross_upper_budget (F : List (OmegaOrientedEdge TreeN.zero))
    (A D : OmegaNode TreeN.zero → TreeR QStar) (r s : TreeR QStar)
    (hr : 𝟘 ≤ r) (hrs : r * s = 𝟙) :
    omegaRealTwo * omegaRealPrimitiveCross F A D ≤
      r * omegaRealEnergyOn A F + s * omegaRealEnergyOn D F := by
  have h := omegaRealPrimitiveCross_lower_budget F A (fun x => -D x) r s hr hrs
  rw [omegaRealEnergyOn_neg, omegaRealPrimitiveCross_neg_right, mul_neg] at h
  have hc := TreeR.add_le_add_left (omegaRealTwo * omegaRealPrimitiveCross F A D) h
  rw [add_zero, add_comm (omegaRealTwo * omegaRealPrimitiveCross F A D),
    add_assoc, neg_add_cancel, add_zero] at hc
  exact hc

theorem omegaRealDenseVariation_probeUpper
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V)
    (G H : List (OmegaOrientedEdge TreeN.zero)) (hG : NodupL G) (_hH : NodupL H) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      (∀ e, InL e G → InL e F) ∧ (∀ e, InL e H → InL e F) ∧
      omegaRealEnergyOn (fun x => TreeR.ofQ (U x) + V x) G ≤
        TreeR.ofQ (omegaEnergyOn TreeN.zero U F) + omegaRealEnergyOn V F +
          TreeR.ofQ (eps (K := QStar) k) := by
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
  have hBudget := omegaRealPrimitiveCross_upper_budget F A D (TreeR.ofQ r) (TreeR.ofQ s)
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
  have hc : omegaRealTwo * omegaRealPrimitiveCross F A V ≤ TreeR.ofQ (eps (K := QStar) k) := by
    rw [hCV]
    exact TreeR.le_trans hBudget hsmall
  have hsum := TreeR.add_le_add_left (omegaRealEnergyOn A F + omegaRealEnergyOn V F) hc
  rw [← omegaRealEnergyOn_polarize F A V] at hsum
  have hsub := omegaRealEnergyOn_cover_le (fun x => A x + V x) G F hG hF hGF
  refine ⟨F,hF,hGF,hHF,?_⟩
  have hresult := TreeR.le_trans hsub hsum
  change omegaRealEnergyOn (fun x => TreeR.ofQ (U x) + V x) G ≤
    omegaRealEnergyOn (fun x => TreeR.ofQ (U x)) F + omegaRealEnergyOn V F + _ at hresult
  rw [omegaRealEnergyOn_ofQ] at hresult
  exact hresult

def OmegaRealPairEnergySamples (U : OmegaNode TreeN.zero → QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar) (x : TreeR QStar) : Prop :=
  ∃ G H : List (OmegaOrientedEdge TreeN.zero), NodupL G ∧ NodupL H ∧
    x = TreeR.ofQ (omegaEnergyOn TreeN.zero U G) + omegaRealEnergyOn V H

theorem omegaRealDenseVariation_upperBounds_iff
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V) (y : TreeR QStar) :
    TreeR.IsUpperBound (OmegaRealSampleEnergySet (fun x => TreeR.ofQ (U x) + V x)) y ↔
      TreeR.IsUpperBound (OmegaRealPairEnergySamples U V) y := by
  constructor
  · intro hu x hx
    obtain ⟨G,H,hG,hH,rfl⟩ := hx
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨F,hF,_,_,h⟩ := omegaRealDenseVariation_probeGap root cs U V M hM hK hV G H hG hH k
    exact TreeR.le_trans h (TreeR.add_le_add_right _ (hu _ ⟨F,hF,rfl⟩))
  · intro hu x hx
    obtain ⟨G,hG,rfl⟩ := hx
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨F,hF,_,_,h⟩ := omegaRealDenseVariation_probeUpper root cs U V M hM hK hV G G hG hG k
    exact TreeR.le_trans h (TreeR.add_le_add_right _ (hu _ ⟨F,F,hF,hF,rfl⟩))

theorem omegaRealDenseVariation_lub_iff
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V) (y : TreeR QStar) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun x => TreeR.ofQ (U x) + V x)) y ↔
      TreeR.IsLUB (OmegaRealPairEnergySamples U V) y := by
  have h := omegaRealDenseVariation_upperBounds_iff root cs U V M hM hK hV
  constructor
  · intro ⟨hu, hl⟩
    exact ⟨(h y).mp hu, fun z hz => hl z ((h z).mpr hz)⟩
  · intro ⟨hu, hl⟩
    exact ⟨(h y).mpr hu, fun z hz => hl z ((h z).mp hz)⟩

end Rootless
end LocalStar
