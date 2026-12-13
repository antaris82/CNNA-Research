import Rootless_Global.G429RadialVariationCarrier
import Rootless_Global.G302BalancedShellRecursion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaRadialTruncatedProfile (H : TreeN) (p : TreeN → QStar) (n : TreeN) : QStar :=
  if TreeN.PathLE n H then p n else 𝟘

theorem omegaRadialVariation_selected_profile (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) :
    omegaRadialVariation root b H p (omegaSelectedWordNode TreeN.zero root w) = omegaRadialTruncatedProfile H p (Word.depth w) := by
  unfold omegaRadialTruncatedProfile
  by_cases h : TreeN.PathLE (Word.depth w) H
  · rw [ite_eq_left h]
    exact omegaRadialVariation_selected_value root b H p w h
  · rw [ite_eq_right h]
    exact omegaRadialVariation_selected_off root b H p w h

theorem omegaRadialVariation_selected_drop (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaEdgeDrop TreeN.zero (omegaRadialVariation root b H p) (omegaSelectedPrimitiveEdge TreeN.zero root w c) =
      omegaRadialTruncatedProfile H p (Word.depth w) + -omegaRadialTruncatedProfile H p (TreeN.succ (Word.depth w)) := by
  change omegaRadialVariation root b H p (omegaSelectedWordNode TreeN.zero root w) +
    -omegaRadialVariation root b H p (omegaSelectedWordNode TreeN.zero root (c::w)) = _
  rw [omegaRadialVariation_selected_profile,omegaRadialVariation_selected_profile]
  <;> rfl

def omegaRadialLayerCost (b n : TreeN) (p : TreeN → QStar) : QStar :=
  omegaWordLevelCount (TreeN.succ b) (TreeN.succ n) * ((p n + -p (TreeN.succ n)) * (p n + -p (TreeN.succ n)))

theorem omegaRadialVariation_shell_energy (root : OmegaNode TreeN.zero) (b H n : TreeN) (p : TreeN → QStar) :
    omegaEnergyOn TreeN.zero (omegaRadialVariation root b H p) (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) =
      omegaRadialLayerCost b n (omegaRadialTruncatedProfile H p) := by
  let a := omegaRadialTruncatedProfile H p n + -omegaRadialTruncatedProfile H p (TreeN.succ n)
  have h : omegaEnergyOn TreeN.zero (omegaRadialVariation root b H p) (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) =
      omegaWordLevelSum (TreeN.succ b) n (fun _ => FinSum.sumC (TreeN.succ b) (fun _ => a*a)) := by
    unfold omegaEnergyOn omegaSectorLevelEdges
    rw [sumL_bindL,← omegaSectorWords_sum]
    apply sumL_congr
    intro w hw
    rw [sectorSumMap,FinSum.sumC_eq_fold,← sumL_eq_sumList]
    apply sumL_congr
    intro c _
    unfold omegaEdgeCost
    rw [omegaRadialVariation_selected_drop,omegaSectorWords_depth _ _ _ hw]
  rw [h,LocalStar.sumC_const,omegaWordLevelSum_const]
  unfold omegaRadialLayerCost
  change omegaWordLevelCount (TreeN.succ b) n * (natCast (TreeN.succ b) * (a*a)) =
    (natCast (TreeN.succ b) * omegaWordLevelCount (TreeN.succ b) n) * (a*a)
  rw [mul_left_comm,← mul_assoc]

def omegaRadialCutCost (b : TreeN) (p : TreeN → QStar) : TreeN → QStar
  | [] => 𝟘
  | _::n => omegaRadialLayerCost b n p + omegaRadialCutCost b p n

theorem omegaRadialVariation_cut_energy (root : OmegaNode TreeN.zero) (b H n : TreeN) (p : TreeN → QStar) :
    omegaEnergyOn TreeN.zero (omegaRadialVariation root b H p) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) =
      omegaRadialCutCost b (omegaRadialTruncatedProfile H p) n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change sumL (appL (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) (omegaEdgeCost TreeN.zero (omegaRadialVariation root b H p)) =
      omegaRadialLayerCost b n (omegaRadialTruncatedProfile H p) + omegaRadialCutCost b (omegaRadialTruncatedProfile H p) n
    rw [sumL_appL]
    change omegaEnergyOn TreeN.zero (omegaRadialVariation root b H p) (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) +
      omegaEnergyOn TreeN.zero (omegaRadialVariation root b H p) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) = _
    rw [omegaRadialVariation_shell_energy,ih]

theorem omegaRadialConeError_energy_exact (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -omegaRadialVariation root b H p x)
      ((𝟙 + -p TreeN.zero)*(𝟙 + -p TreeN.zero) + omegaRadialCutCost b (omegaRadialTruncatedProfile H p) (TreeN.succ H)) := by
  let V := omegaRadialVariation root b H p
  let W := fun x => omegaRootConeIndicator root x + -V x
  let e := (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
  let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (TreeN.succ H)
  have hv := (omegaFiniteCoMoving_intrinsic_iff root (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) V).mp
    (omegaRadialVariation_valid root b H p)
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  have hvp := hv.1 _ ho
  have hvr : V root = p TreeN.zero := omegaRadialVariation_selected_value root b H p [] (TreeN.zero_le H)
  have hd : omegaEdgeDrop TreeN.zero W e = -(𝟙 + -p TreeN.zero) := by
    rw [omegaEdgeDrop_sub_potentials]
    change omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙) e +
      -(V (omegaParent TreeN.zero root) + -V (omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root))) = _
    rw [omegaPrimitiveCutPotential_drop,omegaStep_parent,hvp,zero_add,zero_add,neg_neg,neg_add,neg_neg,hvr]
  have he : omegaEnergyOn TreeN.zero W (omegaRadialCarrier root b H) =
      (𝟙 + -p TreeN.zero)*(𝟙 + -p TreeN.zero) + omegaRadialCutCost b (omegaRadialTruncatedProfile H p) (TreeN.succ H) := by
    change omegaEdgeCost TreeN.zero W e + omegaEnergyOn TreeN.zero W F = _
    rw [omegaRootCone_error_cut,omegaRadialVariation_cut_energy]
    unfold omegaEdgeCost
    rw [hd,neg_mul_neg]
  rw [← he]
  exact omegaRadialConeError_exact_carrier root b H p

end Rootless
end LocalStar
