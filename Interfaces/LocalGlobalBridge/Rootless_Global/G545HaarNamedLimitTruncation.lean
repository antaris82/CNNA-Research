import Rootless_Global.G544HaarTruncationSequentialDensity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarNamedStage_energyName (a : OmegaHaarNamedStage) : CSeq QStar :=
  omegaHaarFormEnergyName (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b)) a.form

theorem omegaHaarNamedStage_energyName_rep (a : OmegaHaarNamedStage) :
    TreeR.mkR (omegaHaarNamedStage_energyName a) = omegaHaarGlobalUnion_energy (omegaHaarNamedStage_union a) := by
  change TreeR.mkR (omegaHaarNamedStage_energyName a) = omegaHaarStageEnergy a.index.b a.stage
  unfold omegaHaarNamedStage_energyName omegaHaarStageEnergy
  exact congrArg (omegaHaarFormEnergyValue (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b))) a.represents

theorem omegaHaarNamedStage_energy_exact (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarNamedStage_pinned p a).potential) (TreeR.mkR (omegaHaarNamedStage_energyName a)) := by
  rw [omegaHaarNamedStage_energyName_rep]
  exact omegaHaarGlobalGauge_energyInvariant p (omegaHaarNamedStage_union a)

theorem omegaHaarNamedStage_nearProbes (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    OmegaRealEnergyNearProbes (omegaHaarNamedStage_pinned p a).potential (TreeR.mkR (omegaHaarNamedStage_energyName a)) := by
  rw [omegaHaarNamedStage_energyName_rep]
  intro k
  obtain ⟨n,hn⟩ := omegaHaarStageCut_converges a.index.root a.index.b a.stage k
  let F := omegaSectorEdgeCut TreeN.zero a.index.root (TreeN.succ (TreeN.succ a.index.b)) n
  refine ⟨F,omegaSectorEdgeCut_nodup _ _ _ _,?_⟩
  have he : omegaRealEnergyOn (omegaHaarNamedStage_pinned p a).potential F =
      omegaRealEnergyOn (omegaHaarStagePotential a.index.root a.index.b a.stage) F := by
    apply omegaRealEnergyOn_eq_of_drops
    intro e
    exact omegaHaarGlobalUnion_pinned_edge p (omegaHaarNamedStage_union a) e
  rw [he]
  exact (hn n (TreeN.le_refl n)).2

def omegaHaarNamedStage_truncation (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    OmegaPrimitiveTruncationData p (omegaHaarNamedStage_pinned p a).potential :=
  omegaPrimitiveTruncation_of_locatedEnergy p (omegaHaarNamedStage_pinned p a).potential
    (omegaHaarNamedStage_edgeName a) (omegaHaarNamedStage_pinned_edgeName p a) (constSeq 𝟘)
    (by change TreeR.ofQ (𝟘 : QStar) = _; rw [TreeR.ofQ_zero,(omegaHaarNamedStage_pinned p a).gauge])
    (omegaHaarNamedStage_energyName a)
    (fun F hF => (omegaHaarNamedStage_energy_exact p a).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarNamedStage_nearProbes p a)

theorem omegaHaarNamedEnergyLimit_error (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p)
    (k n : TreeN) (hn : TreeN.PathLE (A.modulus k) n) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyLimit p A).potential v + -(omegaHaarNamedEnergyStages p A n).potential v) F ≤ TreeR.ofQ (eps k) := by
  let V := omegaHaarNamedEnergyStages p A
  let L := omegaHaarNamedEnergyLimit p A
  have he : OmegaPinnedRealEdgewiseConverges V L :=
    omegaPinnedRealCauchyLimitCarrier_edgewise V A.modulus A.cauchy (omegaHaarNamedEnergyApproxData p A)
  apply omegaConverges_le_of_eventual_bound
    (fun m => omegaRealEnergyOn (fun v => (V m).potential v + -(V n).potential v) F)
    (omegaRealEnergyOn (fun v => L.potential v + -(V n).potential v) F)
    (TreeR.ofQ (eps (K := QStar) k))
    (omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn V L he n F)
    (A.modulus k)
  intro m hm
  exact A.cauchy k m n hm hn F hF

def omegaHaarNamedEnergyLimit_edgeName (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p)
    (e : OmegaOrientedEdge TreeN.zero) : CSeq QStar :=
  TreeR.approxSeq (omegaPinnedRealEnergyCauchy_edgeDrop_rcauchyMod (omegaHaarNamedEnergyStages p A) A.modulus A.cauchy e)
    ((omegaHaarNamedEnergyApproxData p A).approximates e)

theorem omegaHaarNamedEnergyLimit_edgeName_rep (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.mkR (omegaHaarNamedEnergyLimit_edgeName p A e) = omegaRealEdgeDrop (omegaHaarNamedEnergyLimit p A).potential e :=
  (omegaPinnedRealCauchyLimitPotential_edge (omegaHaarNamedEnergyStages p A) A.modulus A.cauchy (omegaHaarNamedEnergyApproxData p A) e).symm

def omegaHaarNamedEnergyLimit_cut (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  let j := TreeN.succ (TreeN.succ k)
  (omegaHaarNamedStage_truncation p (A.stage (A.modulus j))).cuts j

theorem omegaHaarNamedEnergyLimit_cut_nodup (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) :
    NodupL (omegaHaarNamedEnergyLimit_cut p A k) :=
  (omegaHaarNamedStage_truncation p (A.stage (A.modulus (TreeN.succ (TreeN.succ k))))).nodup _

theorem omegaHaarNamedEnergyLimit_cut_tail (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) :
    OmegaRealPrimitiveExteriorBound (omegaHaarNamedEnergyLimit p A).potential (omegaHaarNamedEnergyLimit_cut p A k) (eps k) := by
  let j := TreeN.succ (TreeN.succ k)
  let a := A.stage (A.modulus j)
  let D := omegaHaarNamedStage_truncation p a
  let F := D.cuts j
  let U := (omegaHaarNamedEnergyLimit p A).potential
  let W := (omegaHaarNamedStage_pinned p a).potential
  let V := fun v => U v + -W v
  intro G hG
  have hV : SComplex.sumRL G (omegaRealPrimitiveExteriorCost V F) ≤ TreeR.ofQ (eps j) := by
    rw [omegaRealExterior_sum_filter]
    exact omegaHaarNamedEnergyLimit_error p A j (A.modulus j) (TreeN.le_refl _) _ (nodup_filterL _ hG)
  have hW : SComplex.sumRL G (omegaRealPrimitiveExteriorCost W F) ≤ TreeR.ofQ (eps j) := by
    apply TreeR.le_trans (D.tail j G hG)
    apply TreeR.ofQ_le_ofQ
    exact eps_le_eps (TreeN.le_trans (TreeN.le_add j j) (TreeN.le_of_lt (TreeN.lt_succ_self (j+j))))
  have he : (fun v => V v + W v) = U := by
    funext v
    exact LocalStar.sub_add_cancel' (U v) (W v)
  have ht := omegaRealExterior_sum_triangle V W F G
  rw [he] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hV)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hW)
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

def omegaHaarNamedEnergyLimit_truncation (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPrimitiveTruncationData p (omegaHaarNamedEnergyLimit p A).potential where
  cuts := fun n => omegaHaarNamedEnergyLimit_cut p A (TreeN.succ (n+n))
  nodup := fun n => omegaHaarNamedEnergyLimit_cut_nodup p A (TreeN.succ (n+n))
  tail := fun n => omegaHaarNamedEnergyLimit_cut_tail p A (TreeN.succ (n+n))
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(omegaHaarNamedEnergyLimit p A).gauge]
  edgeNames := fun _ => omegaHaarNamedEnergyLimit_edgeName p A
  edgeValues := fun _ e _ => omegaHaarNamedEnergyLimit_edgeName_rep p A e

theorem omegaHaarNamedEnergyLimit_energy_exists (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    ∃ E : TreeR QStar, TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarNamedEnergyLimit p A).potential) E :=
  omegaPrimitiveTruncation_energy_exists p (omegaHaarNamedEnergyLimit p A).potential (omegaHaarNamedEnergyLimit_truncation p A)

end Rootless
end LocalStar
