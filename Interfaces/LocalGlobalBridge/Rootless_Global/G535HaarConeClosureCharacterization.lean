import Rootless_Global.G534HaarConeEnergyApproximation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarConeTailTight (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧
    (∀ e, InL e A → OmegaInCone TreeN.zero root e.1) ∧ OmegaRealPrimitiveExteriorBound U A (eps k)

theorem omegaHaarStage_coneTailTight (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    OmegaHaarConeTailTight root (omegaHaarStagePotential root b x) := by
  let U := omegaHaarStagePotential root b x
  let E := omegaHaarStageEnergy b x
  intro k
  obtain ⟨n,hn⟩ := omegaHaarStageCut_converges root b x k
  let A := omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n
  have hA : NodupL A := omegaSectorEdgeCut_nodup _ _ _ _
  have hnear : E ≤ omegaRealEnergyOn U A + TreeR.ofQ (eps k) := (hn n (TreeN.le_refl n)).2
  have hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E := fun F hF => (omegaHaarStageEnergy_exact root b x).1 _ ⟨F,hF,rfl⟩
  refine ⟨A,hA,?_,?_⟩
  · intro e he
    obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root _ n e he
    exact ⟨ArityEmbedding.wordOmega w,(congrArg Prod.fst hw).symm⟩
  · intro F hF
    let B := filterL (fun e => !memB e A) F
    have hB : NodupL B := nodup_filterL _ hF
    have hd : ∀ e, InL e A → InL e B → False := by
      intro e ha hb
      have h := ((inL_filterL_iff (fun e => !memB e A) e F).mp hb).2
      rw [memB_true ha] at h
      cases h
    have hab := hE (appL A B) (nodup_appL_of_disj A B hA hB hd)
    have he : omegaRealEnergyOn U (appL A B) = omegaRealEnergyOn U A + omegaRealEnergyOn U B := by
      unfold omegaRealEnergyOn
      exact SComplex.sumRL_appL (omegaRealEdgeCost U) A B
    rw [he] at hab
    have h := TreeR.le_trans hab hnear
    have ht := TreeR.add_le_add_left (-omegaRealEnergyOn U A) h
    have hcancel (t : TreeR QStar) : -omegaRealEnergyOn U A + (omegaRealEnergyOn U A + t) = t := by
      rw [← add_assoc,neg_add_cancel,zero_add]
    rw [hcancel (omegaRealEnergyOn U B),hcancel (TreeR.ofQ (eps k))] at ht
    rw [omegaRealExterior_sum_filter]
    exact ht

theorem omegaHaarDirectedUnion_coneTailTight (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root) :
    OmegaHaarConeTailTight root (omegaHaarDirectedUnion_potential root a) := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarStage_coneTailTight root x.1 x.2

theorem omegaHaarUnionEnergyApprox_coneTailTight (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaHaarUnionEnergyApprox root U) : OmegaHaarConeTailTight root U := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨a,ha⟩ := h j
  let W := omegaHaarDirectedUnion_potential root a
  let V := fun v => U v + -W v
  obtain ⟨A,hA,hcone,hW⟩ := omegaHaarDirectedUnion_coneTailTight root a j
  refine ⟨A,hA,hcone,?_⟩
  intro F hF
  have hV : SComplex.sumRL F (omegaRealPrimitiveExteriorCost V A) ≤ TreeR.ofQ (eps j) := by
    rw [omegaRealExterior_sum_filter]
    exact ha _ (nodup_filterL _ hF)
  have he : (fun v => V v + W v) = U := by
    funext v
    dsimp only [V]
    rw [add_assoc,neg_add_cancel,add_zero]
  have ht := omegaRealExterior_sum_triangle V W A F
  rw [he] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hV)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hW F hF))
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

theorem omegaHaarConeTailTight_energyApprox (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaHaarConeTailTight root U) : OmegaHaarUnionEnergyApprox root U := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨A,hA,hcone,hr⟩ := h (TreeN.succ (j+j))
  obtain ⟨c,hc⟩ := omegaFiniteRealEdges_rationalApprox A U (TreeN.succ (omegaSelectedSoftPrecisionIndex A (j+j)))
  let V := fun v => TreeR.ofQ (omegaRationalPrimitiveTruncation root A 𝟘 c v)
  have hV : ∀ e, ¬ InL e A → omegaRealEdgeDrop V e = 𝟘 := by
    intro e he
    dsimp only [V]
    rw [omegaRealEdgeDrop_ofQ,omegaRationalPrimitiveTruncation_outside root A 𝟘 c e he,TreeR.ofQ_zero]
  have hVU : ∀ F, NodupL F → omegaRealEnergyOn (fun v => V v + -U v) F ≤ TreeR.ofQ (eps j) := by
    intro F hF
    exact TreeR.le_trans (omegaRationalPrimitiveTruncation_stage_error root U A hA 𝟘 c j hc hr F hF)
      (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))
  obtain ⟨a,ha⟩ := omegaHaarUnion_finiteConeGradient_approx root V A hA hcone hV j
  let W := omegaHaarDirectedUnion_potential root a
  refine ⟨a,?_⟩
  intro F hF
  have he : (fun v => U v + -W v) = fun v => -(V v + -U v) + (V v + -W v) := by
    funext v
    rw [neg_add,neg_neg,add_comm (-V v) (U v),add_assoc (U v) (-V v) (V v + -W v),← add_assoc (-V v) (V v) (-W v),neg_add_cancel,zero_add]
  rw [he]
  have ht := omegaRealEnergyOn_triangle (fun v => -(V v + -U v)) (fun v => V v + -W v) F
  rw [omegaRealEnergyOn_neg] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hVU F hF))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (ha F hF))
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

theorem omegaHaarUnionEnergyApprox_iff_coneTailTight (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaHaarUnionEnergyApprox root U ↔ OmegaHaarConeTailTight root U :=
  ⟨omegaHaarUnionEnergyApprox_coneTailTight root U,omegaHaarConeTailTight_energyApprox root U⟩

end Rootless
end LocalStar
