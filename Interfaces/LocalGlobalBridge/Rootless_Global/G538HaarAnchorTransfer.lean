import Rootless_Global.G537HaarAnchoredStageOrder

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarAnchorTransfer (a d : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) : OmegaHaarBalancedStage d.b :=
  ⟨omegaHaarSectorTransfer a.b d.b a.root d.root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
    (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos d.b)) (omegaHaarBranching_sub_one_pos d.b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val,
    omegaHaarSectorTransfer_projection_fixed a.b d.b a.root d.root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
      (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos d.b)) (omegaHaarBranching_sub_one_pos d.b)
      TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val⟩

theorem omegaHaarAnchorTransfer_trace (a d : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) :
    OmegaHaarStageTrace d.root d.b (omegaHaarStagePotential a.root a.b x) (omegaHaarAnchorTransfer a d x) :=
  omegaHaarSectorTransfer_trace a.b d.b a.root d.root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos a.b))
    (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos d.b)) (omegaHaarBranching_sub_one_pos d.b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val

theorem omegaHaarAnchorTransfer_cutConverges (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (x : OmegaHaarBalancedStage a.b) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (omegaHaarStagePotential a.root a.b x)
      (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n)) (omegaHaarStageEnergy a.b x) := by
  let U := omegaHaarStagePotential a.root a.b x
  let E := omegaHaarStageEnergy a.b x
  intro k
  obtain ⟨N,hN⟩ := omegaHaarStageCut_converges a.root a.b x k
  let A := omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) N
  obtain ⟨m,hm⟩ := omegaHaarAnchorLE_probeCovered a d h N A (fun _ he => he)
  refine ⟨m,fun n hn => ⟨?_,?_⟩⟩
  · have hu := (omegaHaarStageEnergy_exact a.root a.b x).1
      (omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))
      ⟨omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n,omegaSectorEdgeCut_nodup _ _ _ _,rfl⟩
    have hp := TreeR.add_le_add_left E (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at hp
    exact TreeR.le_trans hu hp
  · have hc := omegaRealEnergyOn_cover_le U A (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n)
      (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _)
      (fun e he => omegaSectorEdgeCut_nested TreeN.zero d.root _ m n hn e (hm e he))
    exact TreeR.le_trans (hN N (TreeN.le_refl N)).2 (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hc)

theorem omegaHaarAnchorTransfer_preservesPotential (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (x : OmegaHaarBalancedStage a.b) :
    omegaHaarStagePotential d.root d.b (omegaHaarAnchorTransfer a d x) = omegaHaarStagePotential a.root a.b x := by
  let U := omegaHaarStagePotential a.root a.b x
  let y := omegaHaarAnchorTransfer a d x
  let W := omegaHaarStagePotential d.root d.b y
  let E := omegaHaarStageEnergy a.b x
  let V := fun v => W v + -U v
  have hn : OmegaSelectedRealMeanSquareNull d.root (TreeN.succ (TreeN.succ d.b)) V :=
    omegaRealCylinderTrace_same_null (natCast_pos (TreeN.zero_lt_succ _)) d.root W U _
      (omegaHaarStageTrace_self d.root d.b y) (omegaHaarAnchorTransfer_trace a d x)
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  have hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E :=
    fun F hF => (omegaHaarStageEnergy_exact a.root a.b x).1 _ ⟨F,hF,rfl⟩
  have hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ E := by
    rw [he]
    intro F hF
    exact TreeR.le_trans ((omegaHaarStageEnergy_exact d.root d.b y).1 _ ⟨F,hF,rfl⟩)
      (omegaHaarStageTrace_energy_le d.root d.b U y (omegaHaarAnchorTransfer_trace a d x) E hE)
  have hz := omegaRealSectorDirichlet_unique (TreeN.succ d.b) d.root (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarBranching_sub_one_pos d.b) U V E hE (omegaHaarAnchorTransfer_cutConverges a d h x)
    (fun v => omegaHaarRealLift_nestedKirchhoff a.b d.b a.root (natCast_pos (TreeN.zero_lt_succ _))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero)
      x.val (omegaHaarStageChildIncl a.b d.b h.1) (fun _ => rfl) v) hn hM
  funext v
  have hv := congrArg (fun t : TreeR QStar => t + U v) (hz v)
  change (W v + -U v) + U v = 𝟘 + U v at hv
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hv
  exact hv

theorem omegaHaarAnchorTransfer_injective (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) :
    Function.Injective (omegaHaarAnchorTransfer a d) := by
  intro x y he
  apply omegaHaarStagePotential_injective a.root a.b
  exact (omegaHaarAnchorTransfer_preservesPotential a d h x).symm.trans
    ((congrArg (omegaHaarStagePotential d.root d.b) he).trans (omegaHaarAnchorTransfer_preservesPotential a d h y))

theorem omegaHaarAnchorTransfer_self (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) :
    omegaHaarAnchorTransfer a a x = x := by
  apply omegaHaarStagePotential_injective a.root a.b
  exact omegaHaarAnchorTransfer_preservesPotential a a (omegaHaarAnchorLE_refl a) x

theorem omegaHaarAnchorTransfer_comp (a d s : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (g : OmegaHaarAnchorLE d s) (x : OmegaHaarBalancedStage a.b) :
    omegaHaarAnchorTransfer d s (omegaHaarAnchorTransfer a d x) = omegaHaarAnchorTransfer a s x := by
  apply omegaHaarStagePotential_injective s.root s.b
  exact (omegaHaarAnchorTransfer_preservesPotential d s g (omegaHaarAnchorTransfer a d x)).trans
    ((omegaHaarAnchorTransfer_preservesPotential a d h x).trans
      (omegaHaarAnchorTransfer_preservesPotential a s (omegaHaarAnchorLE_trans a d s h g) x).symm)

theorem omegaHaarAnchorTransfer_energy (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (x : OmegaHaarBalancedStage a.b) : omegaHaarStageEnergy d.b (omegaHaarAnchorTransfer a d x) = omegaHaarStageEnergy a.b x := by
  have hx := omegaHaarStageEnergy_exact a.root a.b x
  have hy := omegaHaarStageEnergy_exact d.root d.b (omegaHaarAnchorTransfer a d x)
  rw [omegaHaarAnchorTransfer_preservesPotential a d h x] at hy
  exact TreeR.le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)

end Rootless
end LocalStar
