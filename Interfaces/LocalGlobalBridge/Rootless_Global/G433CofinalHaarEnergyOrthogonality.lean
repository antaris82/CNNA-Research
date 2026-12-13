import Rootless_Global.G428ShiftedHaarOrthogonality
import Rootless_Global.G0j28ExactPrimitiveEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaCofinalCrossZero (U V : OmegaNode TreeN.zero → QStar) : Prop :=
  ∀ F : List (OmegaOrientedEdge TreeN.zero), ∃ G : List (OmegaOrientedEdge TreeN.zero),
    NodupL G ∧ (∀ e, InL e F → InL e G) ∧ omegaFiniteCrossEnergy TreeN.zero G U V = 𝟘

theorem omegaShiftedHaarMode_nested_cofinal_cross_zero (b : TreeN) (root : OmegaNode TreeN.zero)
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘) :
    OmegaCofinalCrossZero (omegaShiftedHaarMode b root A)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (d::u)) B) := by
  let v := omegaSelectedWordNode TreeN.zero root (d::u)
  let U := omegaShiftedHaarMode b root A
  let V := omegaShiftedHaarMode b v B
  intro F
  obtain ⟨n,hn⟩ := omegaShiftedHaarMode_finite_cover b v B z label hl F
  let C := omegaSectorEdgeCut TreeN.zero v (TreeN.succ b) n
  let G := FTree.dedupL (appL C F)
  have hG := FTree.nodup_dedupL (appL C F)
  have hCG : ∀ e, InL e C → InL e G := fun e he => (FTree.mem_dedupL _ e).mpr (inL_appL_left F he)
  have hFG : ∀ e, InL e F → InL e G := fun e he => (FTree.mem_dedupL _ e).mpr (inL_appL_right C he)
  refine ⟨G,hG,hFG,?_⟩
  have hz : ∀ e, InL e G → ¬ InL e C → omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    intro e he hc
    have hf : InL e F := by
      cases inL_appL_cases C F ((FTree.mem_dedupL _ e).mp he) with
      | inl h => exact (hc h).elim
      | inr h => exact h
    letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
    have hv : omegaEdgeDrop TreeN.zero V e = 𝟘 := by
      by_cases h : omegaEdgeDrop TreeN.zero V e = 𝟘
      · exact h
      · exact (hc (hn e hf h)).elim
    rw [hv,mul_zero]
  change sumL G (fun e => omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero V e) = 𝟘
  rw [← sumL_sub_carrier (omegaSectorEdgeCut_nodup _ _ _ _) hG hCG hz]
  exact omegaShiftedHaarMode_nested_cut_cross_zero b n root A B z label hl u d hbal

theorem omegaShiftedHaarMode_disjoint_cofinal_cross_zero (b : TreeN) (root v : OmegaNode TreeN.zero)
    (A B : TreeN → QStar)
    (hdis : ∀ x, OmegaInCone TreeN.zero root x → ¬ OmegaInCone TreeN.zero v x) :
    OmegaCofinalCrossZero (omegaShiftedHaarMode b root A) (omegaShiftedHaarMode b v B) := by
  intro F
  exact ⟨FTree.dedupL F,FTree.nodup_dedupL F,fun e he => (FTree.mem_dedupL F e).mpr he,
    omegaShiftedHaarMode_disjoint_cross_zero b root v A B _ hdis⟩

theorem omegaCofinalCrossZero_symm (U V : OmegaNode TreeN.zero → QStar)
    (h : OmegaCofinalCrossZero U V) : OmegaCofinalCrossZero V U := by
  intro F
  obtain ⟨G,hG,hsub,hz⟩ := h F
  exact ⟨G,hG,hsub,(omegaFiniteCrossEnergy_comm TreeN.zero G V U).trans hz⟩

theorem omegaProbeEnergy_mono_carrier (U : OmegaNode TreeN.zero → QStar)
    (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (hsub : ∀ e, InL e F → InL e G) : omegaEnergyOn TreeN.zero U F ≤ omegaEnergyOn TreeN.zero U G := by
  unfold omegaEnergyOn
  apply sectorSum_le_cover F G _ hF hG
  · intro e
    exact mul_self_nonneg _
  · intro e he hn
    exact (hn (hsub e he)).elim

theorem omegaEnergyOn_add_of_cross_zero (U V : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (h : omegaFiniteCrossEnergy TreeN.zero F U V = 𝟘) :
    omegaEnergyOn TreeN.zero (fun x => U x + V x) F = omegaEnergyOn TreeN.zero U F + omegaEnergyOn TreeN.zero V F := by
  have he := omegaEnergyOn_add_scaled TreeN.zero F U V 𝟙
  have hf : (fun x => U x + (𝟙 : QStar)*V x) = fun x => U x + V x := by
    funext x
    rw [one_mul]
  rw [hf,h,mul_zero,add_zero,one_mul (𝟙 : QStar),one_mul (omegaEnergyOn TreeN.zero V F)] at he
  exact he

theorem omegaCofinalCrossZero_energy_exact (U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaExactPrimitiveEnergy TreeN.zero U E) (hV : OmegaExactPrimitiveEnergy TreeN.zero V M)
    (h : OmegaCofinalCrossZero U V) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => U x + V x) (E+M) := by
  constructor
  · intro F hF
    obtain ⟨G,hG,hsub,hz⟩ := h F
    apply le_trans (omegaProbeEnergy_mono_carrier _ F G hF hG hsub)
    rw [omegaEnergyOn_add_of_cross_zero U V G hz]
    exact le_trans (add_le_add_right _ (hU.1 G hG)) (add_le_add_left _ (hV.1 G hG))
  · intro L hL
    apply add_le_of_le_sub
    apply hU.2
    intro F hF
    apply le_sub_iff_add_le
    rw [add_comm (omegaEnergyOn TreeN.zero U F) M]
    apply add_le_of_le_sub
    apply hV.2
    intro H hH
    apply le_sub_iff_add_le
    obtain ⟨G,hG,hsub,hz⟩ := h (appL F H)
    have hf := omegaProbeEnergy_mono_carrier U F G hF hG (fun e he => hsub e (inL_appL_left H he))
    have hh := omegaProbeEnergy_mono_carrier V H G hH hG (fun e he => hsub e (inL_appL_right F he))
    rw [add_comm (omegaEnergyOn TreeN.zero V H) (omegaEnergyOn TreeN.zero U F)]
    apply le_trans (le_trans (add_le_add_right _ hf) (add_le_add_left _ hh))
    rw [← omegaEnergyOn_add_of_cross_zero U V G hz]
    exact hL G hG

theorem omegaShiftedHaarMode_exact_rational_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (A : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaShiftedHaarMode (TreeN.succ b) root A)
      (omegaBalancedAmplitudeNorm (TreeN.succ b) A * (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))) := by
  let U := omegaShiftedHaarMode (TreeN.succ b) root A
  have h := omegaShiftedHaarMode_global_energy_exact b root A z label hl
  constructor
  · intro F hF
    apply TreeR.le_of_ofQ_le
    have he := h.1 (TreeR.ofQ (omegaEnergyOn TreeN.zero U F))
      ⟨F,hF,(omegaRealEnergyOn_ofQ U F).symm⟩
    exact he
  · intro M hM
    apply TreeR.le_of_ofQ_le
    apply h.2 (TreeR.ofQ M)
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [omegaRealEnergyOn_ofQ]
    exact TreeR.ofQ_le_ofQ (hM F hF)

theorem omegaShiftedHaarMode_nested_energy_exact (b : TreeN) (root : OmegaNode TreeN.zero)
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (d : Child (TreeN.succ (TreeN.succ b)))
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => B c.idx) = 𝟘) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaShiftedHaarMode (TreeN.succ b) root A x +
        omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (d::u)) B x)
      (omegaBalancedAmplitudeNorm (TreeN.succ b) A * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))) +
        omegaBalancedAmplitudeNorm (TreeN.succ b) B * (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))) :=
  omegaCofinalCrossZero_energy_exact _ _ _ _ (omegaShiftedHaarMode_exact_rational_energy b root A z label hl)
    (omegaShiftedHaarMode_exact_rational_energy b _ B z label hl)
    (omegaShiftedHaarMode_nested_cofinal_cross_zero (TreeN.succ b) root A B z label hl u d hbal)

end Rootless
end LocalStar
