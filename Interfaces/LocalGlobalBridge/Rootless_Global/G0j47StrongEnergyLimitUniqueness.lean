import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaPinnedRealStrongConverges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN,
    ∀ n : TreeN, TreeN.PathLE N n →
      ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
        omegaRealEnergyOn
          (fun v => L.potential v + -(V n).potential v) F ≤
          TreeR.ofQ (eps (K := QStar) k)

theorem omegaRealTwo_mul_eq_add (x : TreeR QStar) :
    omegaRealTwo * x = x + x := by
  unfold omegaRealTwo
  rw [right_distrib, one_mul]

theorem omegaRealFourEps_shift (k : TreeN) :
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) =
      TreeR.ofQ (eps (K := QStar) k) := by
  have hHalf :
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
        TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) := by
    rw [← TreeR.ofQ_add, eps_succ_add]
  rw [omegaRealTwo_mul_eq_add, hHalf, ← TreeR.ofQ_add, eps_succ_add]

theorem omegaRealEnergyOn_difference_triangle
    (A B W : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => A v + -B v) F ≤
      omegaRealTwo * omegaRealEnergyOn (fun v => A v + -W v) F +
        omegaRealTwo * omegaRealEnergyOn (fun v => B v + -W v) F := by
  have hf :
      (fun v => A v + -B v) =
        (fun v => (A v + -W v) + -(B v + -W v)) := by
    funext v
    exact (CRing.sub_sub_sub_cancel (A v) (B v) (W v)).symm
  rw [hf]
  have ht := omegaRealEnergyOn_triangle
    (fun v => A v + -W v)
    (fun v => -(B v + -W v)) F
  rw [omegaRealEnergyOn_neg] at ht
  exact ht

theorem omegaPinnedRealStrongLimit_unique
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (hA : OmegaPinnedRealStrongConverges V A)
    (hB : OmegaPinnedRealStrongConverges V B) :
    A = B := by
  apply (omegaPinnedReal_differenceZeroEnergy_iff_eq A B).mp
  intro F hF
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨N₁, hA'⟩ := hA j
  obtain ⟨N₂, hB'⟩ := hB j
  let n := TreeN.maxN N₁ N₂
  have hn₁ : TreeN.PathLE N₁ n := TreeN.le_maxN_left _ _
  have hn₂ : TreeN.PathLE N₂ n := TreeN.le_maxN_right _ _
  have htri := omegaRealEnergyOn_difference_triangle
    A.potential B.potential (V n).potential F
  have hbound :
      omegaRealTwo * omegaRealEnergyOn
          (fun v => A.potential v + -(V n).potential v) F +
        omegaRealTwo * omegaRealEnergyOn
          (fun v => B.potential v + -(V n).potential v) F ≤
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) +
        omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) :=
    TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (hA' n hn₁ F hF))
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (hB' n hn₂ F hF))
  have hsmall := TreeR.le_trans htri hbound
  change omegaRealEnergyOn
    (fun v => A.potential v + -B.potential v) F ≤
    (𝟘 : TreeR QStar) + TreeR.ofQ (eps (K := QStar) k)
  rw [zero_add, ← omegaRealFourEps_shift k]
  exact hsmall

theorem omegaPinnedRealStrongConverges_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (L : OmegaPinnedRealEnergyCarrier a)
    (h : OmegaPinnedRealStrongConverges V L)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealStrongConverges
      (fun n => omegaPinnedRealRebase (V n) b)
      (omegaPinnedRealRebase L b) := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, ?_⟩
  intro n hn F hF
  change omegaRealEnergyOn
      (fun v => (omegaPinnedRealRebase L b).potential v +
        -(omegaPinnedRealRebase (V n) b).potential v) F ≤ _
  rw [omegaPinnedRealRebase_difference_energyOn]
  exact hN n hn F hF

theorem omegaPinnedRealStrongConverges_edgeCost_small
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealStrongConverges V L)
    (e : OmegaOrientedEdge TreeN.zero)
    (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      omegaRealEdgeCost
        (fun v => L.potential v + -(V n).potential v) e ≤
        TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, ?_⟩
  intro n hn
  have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
  have he := hN n hn [e] hsingle
  rw [omegaRealEnergyOn_singleton] at he
  exact he

theorem omegaTrackedRationalLimit_strongConverges
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage T anchor)
      (omegaTrackedRationalLimit T anchor) := by
  intro k
  refine ⟨T.modulus k, ?_⟩
  intro n hn F hF
  change omegaRealEnergyOn (omegaTrackedRationalLimitDifference T anchor n) F ≤
    TreeR.ofQ (eps (K := QStar) k)
  exact omegaTrackedRationalLimit_strongEnergy T anchor k n hn F hF

theorem omegaTrackedRationalLimit_unique_strong
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage T anchor) L) :
    L = omegaTrackedRationalLimit T anchor :=
  omegaPinnedRealStrongLimit_unique
    (omegaTrackedRationalStage T anchor)
    L (omegaTrackedRationalLimit T anchor)
    h (omegaTrackedRationalLimit_strongConverges T anchor)

end Rootless
end LocalStar
