import Rootless_Global.G451HaarBlockDtNBridge

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree

theorem omegaShiftedHaarMode_rebased_cut_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (n+Word.depth u)) =
    omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A)
      (omegaSectorEdgeCut TreeN.zero (omegaSelectedWordNode TreeN.zero root u) (TreeN.succ b) n) := by
  let v := omegaSelectedWordNode TreeN.zero root u
  let C := omegaSectorEdgeCut TreeN.zero v (TreeN.succ b) n
  let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (n+Word.depth u)
  let U := omegaShiftedHaarMode b v A
  change omegaEnergyOn TreeN.zero U F = omegaEnergyOn TreeN.zero U C
  have hsub : ∀ e, InL e C → InL e F := fun e he => omegaHaarRebaseCut_subset TreeN.zero root u n e he
  have hz : ∀ e, InL e F → ¬ InL e C → omegaEdgeCost TreeN.zero U e = 𝟘 := by
    intro e he hc
    letI : DecidableEq QStar := fun a b => LocalStar.decEqK a b
    have hdrop : omegaEdgeDrop TreeN.zero U e = 𝟘 := by
      by_cases h : omegaEdgeDrop TreeN.zero U e = 𝟘
      · exact h
      · obtain ⟨s,c,hs⟩ := omegaShiftedHaarMode_nonzero_selected b v A z label hl e.1 e.2 h
        have hs' : omegaSelectedPrimitiveEdge TreeN.zero v s c = e := hs
        have hm : InL (omegaSelectedPrimitiveEdge TreeN.zero v s c) F := by rw [hs']; exact he
        have hd := (omegaHaarRebaseEdge_cut_iff TreeN.zero root u s c n).mp hm
        apply False.elim
        apply hc
        rw [← hs']
        exact omegaSectorEdgeCut_contains TreeN.zero v (TreeN.succ b) n s c hd
    unfold omegaEdgeCost
    rw [hdrop,zero_mul]
  unfold omegaEnergyOn
  exact (sumL_sub_carrier (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _) hsub hz).symm

theorem omegaShiftedHaarMode_commonCut_converges (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (anchor : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo (fun N => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N)))
      (TreeR.ofQ (omegaBalancedAmplitudeNorm (TreeN.succ b) A * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))) := by
  have h := omegaBalancedCommonCutDtNEnergy_converges b z label hl A anchor
  rw [omegaBalancedSide_global_energy_simple b z label hl A] at h
  intro k
  obtain ⟨m,hm⟩ := h k
  let d := Word.depth u
  refine ⟨d+m,fun N hN => ?_⟩
  have hd : TreeN.PathLE d N := TreeN.le_trans (TreeN.le_add_right d m) hN
  obtain ⟨n,he⟩ := TreeN.exists_of_le hd
  have hmn : TreeN.PathLE m n := by
    rw [he] at hN
    exact TreeN.le_of_add_le_add_left hN
  have hh := hm n hmn
  unfold omegaBalancedCommonCutDtNEnergy at hh
  rw [omegaCutFiniteDtNEnergy_exact anchor _ _ (omegaSectorEdgeCut_nodup _ _ _ _)] at hh
  change TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaShiftedHaarMode (TreeN.succ b)
    (omegaSelectedWordNode TreeN.zero root u) A) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N)) ≤ _ ∧ _ ≤
    TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaShiftedHaarMode (TreeN.succ b)
    (omegaSelectedWordNode TreeN.zero root u) A) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N)) + TreeR.ofQ (eps k)
  rw [he,TreeN.add_comm d n,omegaShiftedHaarMode_rebased_cut_energy (TreeN.succ b) root u A z label hl n,
    omegaShiftedHaarMode_cut_energy (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A z label hl n]
  exact hh

theorem omegaFamilyEnergyOn_cross_zero {α : Type} (F : List (OmegaOrientedEdge TreeN.zero))
    (U : α → OmegaNode TreeN.zero → QStar) (L : List α) (h : OmegaFamilyCrossZeroOn F U L) :
    omegaEnergyOn TreeN.zero (fun x => sumL L (fun a => U a x)) F =
      sumL L (fun a => omegaEnergyOn TreeN.zero (U a) F) := by
  induction L with
  | nil => exact omegaEnergyOn_const TreeN.zero 𝟘 F
  | cons a L ih =>
    have hc : omegaFiniteCrossEnergy TreeN.zero F (U a) (fun x => sumL L (fun b => U b x)) = 𝟘 := by
      rw [omegaFiniteCrossEnergy_sumL_right]
      exact sumL_eq_zero h.1
    change omegaEnergyOn TreeN.zero (fun x => U a x + sumL L (fun b => U b x)) F = _
    rw [omegaEnergyOn_add_of_cross_zero (U a) (fun x => sumL L (fun b => U b x)) F hc, ih h.2]
    rfl

theorem omegaHaarFiniteSum_converges {α : Type} (L : List α) (f : α → TreeN → QStar) (E : α → QStar)
    (h : ∀ a, InL a L → TreeR.ConvergesTo (fun n => TreeR.ofQ (f a n)) (TreeR.ofQ (E a))) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (sumL L (fun a => f a n))) (TreeR.ofQ (sumL L E)) := by
  induction L with
  | nil => exact omegaRealConverges_constant (TreeR.ofQ (𝟘 : QStar))
  | cons a L ih =>
    have hh := TreeR.converges_add (h a (Or.inl rfl)) (ih (fun b hb => h b (Or.inr hb)))
    have hf : (fun n => TreeR.ofQ (f a n) + TreeR.ofQ (sumL L (fun b => f b n))) =
      fun n => TreeR.ofQ (sumL (a::L) (fun b => f b n)) := by
      funext n
      exact (TreeR.ofQ_add (f a n) (sumL L (fun b => f b n))).symm
    rw [hf,← TreeR.ofQ_add] at hh
    exact hh

theorem omegaHaarLiftCutEnergy_converges (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b))) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    TreeR.ConvergesTo (fun N => TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root p)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N))) (TreeR.ofQ (omegaHaarFiniteEnergyPair p p)) := by
  let q := TreeN.succ (TreeN.succ b)
  let L := omegaHaarCoefficientList q p
  let A := omegaHaarCodeAmplitude b p
  let U := fun u : Word (Child q) => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) (A u)
  let F := omegaSectorEdgeCut TreeN.zero root q
  let E := fun u : Word (Child q) => omegaBalancedAmplitudeNorm (TreeN.succ b) (A u) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))
  have h := omegaHaarFiniteSum_converges L (fun u N => omegaEnergyOn TreeN.zero (U u) (F N)) E
    (fun u _ => omegaShiftedHaarMode_commonCut_converges b root u (A u) z label hl anchor)
  rw [omegaHaarFiniteEnergyPair_diagonal b p hp hq]
  intro k
  obtain ⟨m,hm⟩ := h k
  refine ⟨TreeN.maxN p.dep m,fun N hN => ?_⟩
  have hdepth : ∀ u, InL u L → TreeN.PathLE (Word.depth u) N := by
    intro u hu
    exact TreeN.le_trans ((Ground.Tfull_mem p.dep u).mp hu) (TreeN.le_of_maxN_le_left hN)
  have hsep := (omegaHaarSeparatedFamily_iff_nodup root (fun u : Word (Child q) => u) L).mpr (omegaHaarCoefficientList_identity_nodup q p)
  have hc := omegaHaarFamily_common_cut_cross_zero (TreeN.succ b) root (fun u : Word (Child q) => u) A z label hl L N hsep hdepth
    (fun u _ => omegaHaarCodeAmplitude_balanced b p hp u)
  have he : omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root p) (F N) = sumL L (fun u => omegaEnergyOn TreeN.zero (U u) (F N)) := by
    unfold omegaHaarFiniteLift
    rw [omegaEnergyOn_addConstant]
    exact omegaFamilyEnergyOn_cross_zero (F N) U L hc
  change TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root p) (F N)) ≤ TreeR.ofQ (sumL L E) + TreeR.ofQ (eps k) ∧
    TreeR.ofQ (sumL L E) ≤ TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root p) (F N)) + TreeR.ofQ (eps k)
  rw [he]
  exact hm N (TreeN.le_of_maxN_le_right hN)

end Rootless
end LocalStar
