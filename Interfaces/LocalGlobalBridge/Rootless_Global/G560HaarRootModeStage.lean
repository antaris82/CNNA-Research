import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarRootModePot (b : TreeN) (A : OmegaFiniteSectorAmplitude b) (c : QStar) : FinPot (TreeN.succ (TreeN.succ b)) :=
  (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode [] (omegaFiniteSectorAmplitudeExtend b A))).add
    (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarConstantCode _ c))

theorem omegaHaarRootModePot_balanced (b : TreeN) (A : OmegaFiniteSectorAmplitude b) (c : QStar) :
    OmegaHaarFiniteBalanced (omegaHaarRootModePot b A c) :=
  omegaHaarFiniteBalanced_add _ _ (omegaHaarWordPot_balanced _) (omegaHaarWordPot_balanced _)

theorem omegaHaarRootModePot_nil (b : TreeN) (A : OmegaFiniteSectorAmplitude b) (c : QStar)
    (h : FinSum.sumC (TreeN.succ (TreeN.succ b)) A = 𝟘) : (omegaHaarRootModePot b A c).fn [] = c := by
  let hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ (TreeN.succ b))
  have hs : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun d => omegaFiniteSectorAmplitudeExtend b A d.idx) = 𝟘 :=
    (FinSum.sumC_congr (fun d => congrFun (omegaFiniteSectorAmplitudeTable_extend b A) d)).trans h
  change (omegaCylinderCodePot hq (omegaHaarBlockCode [] (omegaFiniteSectorAmplitudeExtend b A))).fn [] +
    (omegaCylinderCodePot hq (omegaHaarConstantCode _ c)).fn [] = c
  rw [omegaHaarBlockCodePot_values hq [] (omegaFiniteSectorAmplitudeExtend b A) hs [],omegaHaarConstantCodePot_nil]
  exact zero_add c

theorem omegaHaarRootModePot_amplitude (b : TreeN) (A : OmegaFiniteSectorAmplitude b) (c : QStar)
    (h : FinSum.sumC (TreeN.succ (TreeN.succ b)) A = 𝟘) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    omegaHaarCodeAmplitude b (omegaHaarRootModePot b A c) u =
      if u = [] then omegaFiniteSectorAmplitudeExtend b A else fun _ => 𝟘 := by
  let hq := natCast_pos (K := QStar) (TreeN.zero_lt_succ (TreeN.succ b))
  have hs : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun d => omegaFiniteSectorAmplitudeExtend b A d.idx) = 𝟘 :=
    (FinSum.sumC_congr (fun d => congrFun (omegaFiniteSectorAmplitudeTable_extend b A) d)).trans h
  unfold omegaHaarCodeAmplitude
  have hv (d : Child (TreeN.succ (TreeN.succ b))) : (omegaHaarRootModePot b A c).fn (d::u) =
      if u = [] then A d else 𝟘 := by
    change (omegaCylinderCodePot hq (omegaHaarBlockCode [] (omegaFiniteSectorAmplitudeExtend b A))).fn (d::u) +
      (omegaCylinderCodePot hq (omegaHaarConstantCode _ c)).fn (d::u) = _
    rw [omegaHaarBlockCodePot_values hq [] (omegaFiniteSectorAmplitudeExtend b A) hs (d::u),omegaHaarConstantCodePot_cons,add_zero]
    change (if u = [] then omegaFiniteSectorAmplitudeExtend b A d.idx else 𝟘) = _
    rw [show omegaFiniteSectorAmplitudeExtend b A d.idx = A d from congrFun (omegaFiniteSectorAmplitudeTable_extend b A) d]
  by_cases hu : u = []
  · rw [ite_eq_left hu]
    apply congrArg (omegaFiniteSectorAmplitudeExtend b)
    funext d
    rw [hv d,ite_eq_left hu]
  · rw [ite_eq_right hu]
    funext k
    unfold omegaFiniteSectorAmplitudeExtend
    split
    · exact (hv _).trans (ite_eq_right hu)
    · rfl

theorem omegaHaarRootModePot_lift (b : TreeN) (root : OmegaNode TreeN.zero) (A : OmegaFiniteSectorAmplitude b) (c : QStar)
    (h : FinSum.sumC (TreeN.succ (TreeN.succ b)) A = 𝟘) :
    omegaHaarFiniteLift b root (omegaHaarRootModePot b A c) =
      fun v => omegaShiftedHaarMode (TreeN.succ b) root (omegaFiniteSectorAmplitudeExtend b A) v + c := by
  funext v
  let p := omegaHaarRootModePot b A c
  let f : Word (Child (TreeN.succ (TreeN.succ b))) → QStar :=
    fun _ => omegaShiftedHaarMode (TreeN.succ b) root (omegaFiniteSectorAmplitudeExtend b A) v
  change omegaHaarCoefficientPotential b root p v + p.fn [] = _
  rw [show p.fn [] = c from omegaHaarRootModePot_nil b A c h]
  apply congrArg (fun t : QStar => t+c)
  unfold omegaHaarCoefficientPotential
  have he : sumL (omegaHaarCoefficientList _ p) (fun u => omegaShiftedHaarMode (TreeN.succ b)
      (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b p u) v) =
      sumL (omegaHaarCoefficientList _ p) (fun u => pt [] u * f u) := by
    apply sumL_congr
    intro u _
    rw [show omegaHaarCodeAmplitude b p u = _ from omegaHaarRootModePot_amplitude b A c h u]
    by_cases hu : u = []
    · subst u
      rw [ite_eq_left rfl,pt_self,one_mul] <;> rfl
    · rw [ite_eq_right hu,omegaShiftedHaarMode_zeroAmplitude,pt_ne hu,zero_mul]
  rw [he,sumL_pt_mem (omegaHaarCoefficientList_nodup _ p) ((Tfull_mem p.dep []).mpr (TreeN.zero_le _)) f]

def omegaHaarRootModeStage (a : OmegaHaarAnchorIndex) (A : OmegaFiniteSectorAmplitude a.b) (c : QStar) : OmegaHaarBalancedStage a.b :=
  (omegaHaarFiniteNamedStage a (omegaHaarRootModePot a.b A c) (omegaHaarRootModePot_balanced a.b A c)).stage

theorem omegaHaarRootModeStage_potential (a : OmegaHaarAnchorIndex) (A : OmegaFiniteSectorAmplitude a.b) (c : QStar)
    (h : FinSum.sumC (TreeN.succ (TreeN.succ a.b)) A = 𝟘) :
    omegaHaarStagePotential a.root a.b (omegaHaarRootModeStage a A c) =
      fun v => TreeR.ofQ (omegaShiftedHaarMode (TreeN.succ a.b) a.root (omegaFiniteSectorAmplitudeExtend a.b A) v + c) := by
  change omegaHaarRealLift a.b a.root (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero)
    (Energy.embed (omegaHaarStageForm a.b) (omegaHaarRootModePot a.b A c)) = _
  erw [omegaHaarRealLift_finite a.b a.root _ _ _ _ _ _ (omegaHaarRootModePot_balanced a.b A c),omegaHaarRootModePot_lift a.b a.root A c h]

end Rootless
end LocalStar
