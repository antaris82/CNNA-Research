import Rootless_Global.G533HaarNullConeCapacity
import Rootless_Global.G508PrimitiveTraceFiniteSupport
import Rootless_Global.G0j51UniformFiniteGradientClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarStageTrace (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarBalancedStage b) : Prop :=
  OmegaRealCylinderTraceOf (natCast_pos (TreeN.zero_lt_succ (TreeN.succ b))) root U
    (omegaHaarFormEmbed (natCast_pos (TreeN.zero_lt_succ (TreeN.succ b))) (le_of_lt (omegaHaarBranching_sub_one_pos b)) x.val)

theorem omegaHaarStageTrace_self (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    OmegaHaarStageTrace root b (omegaHaarStagePotential root b x) x := by
  have h := omegaHaarRealLift_trace_projected b root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) (omegaHaarBranching_sub_one_pos b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val
  rw [x.property] at h
  exact h

theorem omegaRealFiniteGradient_stageTrace (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (hU : ∀ e, ¬ InL e A → omegaRealEdgeDrop U e = 𝟘) :
    ∃ x : OmegaHaarBalancedStage b, OmegaHaarStageTrace root b U x := by
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos b)
  obtain ⟨f,hf,ht⟩ := omegaRealFiniteGradient_formDomain b root hq hp (omegaHaarBranching_sub_one_pos b) U A hA hU
  obtain ⟨X,hX,hB⟩ := hf
  let x := cls X
  have hx : omegaHaarFormEmbed hq hp x = f := hX
  have hb : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x) := by
    rw [hx]
    exact omegaHaarTrackedFormDomain_boundary hq hp f ⟨X,hX,hB⟩
  have he : omegaHaarFormBalanceProjection hq hp x = x := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ hb)
  refine ⟨⟨x,he⟩,?_⟩
  unfold OmegaHaarStageTrace
  change OmegaRealCylinderTraceOf hq root U (omegaHaarFormEmbed hq hp x)
  rw [hx]
  exact ht

theorem omegaHaarStageTrace_energy_lower (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarBalancedStage b)
    (ht : OmegaHaarStageTrace root b U x) (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaHaarStageEnergy b x + omegaRealEnergyOn (fun v => U v + -omegaHaarStagePotential root b x v) F ≤ M := by
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos b)
  have htrace : OmegaRealCylinderTraceOf hq root U (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x.val)) := by
    rw [x.property]
    exact ht
  have h := omegaHaarRealLift_globalSameTrace_lower b root hq hp (omegaHaarBranching_sub_one_pos b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val U htrace M hM F hF
  rw [x.property] at h
  exact h

theorem omegaHaarStageTrace_energy_le (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarBalancedStage b)
    (ht : OmegaHaarStageTrace root b U x) (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ M) : omegaHaarStageEnergy b x ≤ M := by
  have h := omegaHaarStageTrace_energy_lower root b U x ht M hM [] trivial
  change omegaHaarStageEnergy b x + 𝟘 ≤ M at h
  rw [add_zero] at h
  exact h

theorem omegaHaarStageTrace_residual_bound (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarBalancedStage b)
    (ht : OmegaHaarStageTrace root b U x) (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ M) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U v + -omegaHaarStagePotential root b x v) F ≤ M := by
  have h := omegaHaarStageTrace_energy_lower root b U x ht M hM F hF
  have hn : (𝟘 : TreeR QStar) ≤ omegaHaarStageEnergy b x := by
    have h0 := (omegaHaarStageEnergy_exact root b x).1 _ ⟨[],trivial,rfl⟩
    exact h0
  have hl := TreeR.add_le_add_right (omegaRealEnergyOn (fun v => U v + -omegaHaarStagePotential root b x v) F) hn
  rw [zero_add] at hl
  exact TreeR.le_trans hl h

theorem omegaHaarStageTrace_residual_null (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (x : OmegaHaarBalancedStage b)
    (ht : OmegaHaarStageTrace root b U x) :
    OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) (fun v => U v + -omegaHaarStagePotential root b x v) :=
  omegaRealCylinderTrace_same_null (natCast_pos (TreeN.zero_lt_succ _)) root U (omegaHaarStagePotential root b x) _ ht
    (omegaHaarStageTrace_self root b x)

theorem omegaHaarNullProbe_budget_largeArity (F : List (OmegaOrientedEdge TreeN.zero))
    (M : QStar) (k : TreeN) :
    ∃ B : TreeN, ∀ b, TreeN.PathLE B b →
      natCast (countL F) * ((𝟙 + 𝟙) * (inv (natCast (TreeN.succ (TreeN.succ b)) + -𝟙) * M) +
        (𝟙 + 𝟙) * (inv (natCast (TreeN.succ (TreeN.succ b)) + -𝟙) * M)) ≤ eps k := by
  let C : QStar := natCast (countL F) * (((𝟙 + 𝟙) + (𝟙 + 𝟙)) * M)
  let t : QStar := eps k
  let B := archBound (C * inv t)
  refine ⟨B,?_⟩
  intro b hb
  let a : QStar := natCast (TreeN.succ (TreeN.succ b)) + -𝟙
  have ha : 𝟘 < a := omegaHaarBranching_sub_one_pos b
  have he : a = natCast (TreeN.succ b) := by
    change (𝟙 + natCast (TreeN.succ b)) + -𝟙 = _
    rw [add_comm (𝟙 : QStar),CRing.add_sub_cancel_right]
  have hB : C * inv t ≤ a := by
    rw [he]
    exact TOField.le_trans (le_archBound (C * inv t)) (natCast_le (TreeN.le_trans hb (TreeN.le_of_lt (TreeN.lt_succ_self b))))
  have h := TOField.mul_le_mul_of_nonneg_right (le_of_lt (eps_pos (K := QStar) k)) hB
  change (C * inv t) * t ≤ a * t at h
  rw [mul_assoc,inv_mul_cancel' (ne_zero_of_pos (eps_pos (K := QStar) k)),mul_one] at h
  have h' := TOField.mul_le_mul_of_nonneg_right (le_of_lt (inv_pos ha)) h
  rw [mul_right_comm a t (inv a),mul_inv_self (ne_zero_of_pos ha),one_mul] at h'
  have hc : natCast (countL F) * ((𝟙 + 𝟙) * (inv a * M) + (𝟙 + 𝟙) * (inv a * M)) = C * inv a := by
    rw [← right_distrib, mul_comm (inv a) M,
      ← mul_assoc ((𝟙 + 𝟙) + (𝟙 + 𝟙)) M (inv a), ← mul_assoc (natCast (countL F)) (((𝟙 + 𝟙) + (𝟙 + 𝟙)) * M) (inv a)]
  change natCast (countL F) * ((𝟙 + 𝟙) * (inv a * M) + (𝟙 + 𝟙) * (inv a * M)) ≤ t
  rw [hc]
  exact h'

theorem omegaHaarUnion_approx_of_nearConeProbes (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hnear : ∀ k, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧
      (∀ e, InL e A → OmegaInCone TreeN.zero root e.1) ∧ E ≤ omegaRealEnergyOn U A + TreeR.ofQ (eps k))
    (htrace : ∀ b, ∃ x : OmegaHaarBalancedStage b, OmegaHaarStageTrace root b U x) :
    OmegaHaarUnionEnergyApprox root U := by
  obtain ⟨N,hN⟩ := TreeR.archimedean E
  let M : QStar := natCast N
  have hM : E ≤ TreeR.ofQ M := TreeR.le_of_lt hN
  intro k
  let l := TreeN.succ k
  obtain ⟨A,hA,hcone,hnearA⟩ := hnear l
  obtain ⟨d,n,hd⟩ := omegaHaarConeProbe_hasCut root A hcone
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform M (natCast_nonneg N) l
  obtain ⟨B,hB⟩ := omegaHaarNullProbe_budget_largeArity A M j
  let b := TreeN.maxN d B
  obtain ⟨x,hx⟩ := htrace b
  let W := omegaHaarStagePotential root b x
  let V := fun v => U v + -W v
  have hv : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ TreeR.ofQ M := by
    intro F hF
    exact TreeR.le_trans (omegaHaarStageTrace_residual_bound root b U x hx E hE F hF) hM
  have hc := omegaRealNull_cutProbe_bound (TreeN.succ (TreeN.succ b)) root (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarBranching_sub_one_pos b) V (omegaHaarStageTrace_residual_null root b U x hx) M (natCast_nonneg N) hv A n
    (fun e he => omegaHaarConeEdgeCut_mono root d b n n (TreeN.le_maxN_left d B) (TreeN.le_refl n) e (hd e he))
  have hs : omegaRealEnergyOn V A ≤ TreeR.ofQ (eps j) := TreeR.le_trans hc (TreeR.ofQ_le_ofQ (hB b (TreeN.le_maxN_right d B)))
  have hw := (omegaHaarStageEnergy_exact root b x).1 _ ⟨A,hA,rfl⟩
  have hwM := TreeR.le_trans hw (TreeR.le_trans (omegaHaarStageTrace_energy_le root b U x hx E hE) hM)
  have hu := hj U W A hwM hs
  have hclose := TreeR.le_trans hnearA (TreeR.add_le_add_right (TreeR.ofQ (eps l)) (TreeR.le_trans hu (TreeR.add_le_add_right (TreeR.ofQ (eps l)) hw)))
  rw [add_assoc,← TreeR.ofQ_add,eps_succ_add] at hclose
  refine ⟨omegaHaarDirectedUnion_include root b x,?_⟩
  intro F hF
  have h := omegaHaarStageTrace_energy_lower root b U x hx E hE F hF
  have h' := TreeR.add_le_add_left (-omegaHaarStageEnergy b x) (TreeR.le_trans h hclose)
  have he (t : TreeR QStar) : -omegaHaarStageEnergy b x + (omegaHaarStageEnergy b x + t) = t := by
    rw [← add_assoc,neg_add_cancel,zero_add]
  rw [he (omegaRealEnergyOn V F),he (TreeR.ofQ (eps k))] at h'
  exact h'

theorem omegaHaarUnion_finiteConeGradient_approx (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (hcone : ∀ e, InL e A → OmegaInCone TreeN.zero root e.1)
    (hU : ∀ e, ¬ InL e A → omegaRealEdgeDrop U e = 𝟘) : OmegaHaarUnionEnergyApprox root U := by
  apply omegaHaarUnion_approx_of_nearConeProbes root U (omegaRealEnergyOn U A)
  · intro F hF
    exact omegaRealEnergyOn_le_support U A F hA hF hU
  · intro k
    refine ⟨A,hA,hcone,?_⟩
    have h := TreeR.add_le_add_left (omegaRealEnergyOn U A) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at h
    exact h
  · intro b
    exact omegaRealFiniteGradient_stageTrace root b U A hA hU

end Rootless
end LocalStar
