import Rootless_Global.G525HaarNestedReminimization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarStageForm (b : TreeN) : PosForm (TreeN.succ (TreeN.succ b)) :=
  omegaHaarFormNorm (TreeN.succ (TreeN.succ b)) (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b))

def OmegaHaarBalancedStage (b : TreeN) : Type :=
  {x : Comp (omegaHaarStageForm b) // omegaHaarFormBalanceProjection (natCast_pos (TreeN.zero_lt_succ (TreeN.succ b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) x = x}

def omegaHaarStagePotential (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    OmegaNode TreeN.zero → TreeR QStar :=
  omegaHaarRealLift b root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos b))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val

def omegaHaarStageTransfer (root : OmegaNode TreeN.zero) (b d : TreeN) (x : OmegaHaarBalancedStage b) : OmegaHaarBalancedStage d :=
  ⟨omegaHaarSectorTransfer b d root root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos b))
    (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos d)) (omegaHaarBranching_sub_one_pos d)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val,
    omegaHaarSectorTransfer_projection_fixed b d root root (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos b))
      (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos d)) (omegaHaarBranching_sub_one_pos d)
      TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val⟩

def omegaHaarStageChildIncl (b d : TreeN) (h : TreeN.PathLE b d) :
    Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d)) :=
  fun c => ⟨c.idx,TreeN.lt_of_lt_of_le c.lt (TreeN.PathLE.succ_le UnitChild.only UnitChild.only
    (TreeN.PathLE.succ_le UnitChild.only UnitChild.only h))⟩

theorem omegaHaarStagePotential_injective (root : OmegaNode TreeN.zero) (b : TreeN) :
    Function.Injective (omegaHaarStagePotential root b) := by
  intro x y h
  apply Subtype.ext
  have he := (omegaHaarRealLift_eq_iff_sameProjection b root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) (omegaHaarBranching_sub_one_pos b)
    TreeZ.zeroZ TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val y.val).mp h
  rw [x.property,y.property] at he
  exact he

theorem omegaHaarStageTransfer_self (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    omegaHaarStageTransfer root b b x = x := by
  apply Subtype.ext
  exact (omegaHaarSectorTransfer_self b root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) (omegaHaarBranching_sub_one_pos b)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val).trans x.property

theorem omegaHaarStageTransfer_preservesPotential (root : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (x : OmegaHaarBalancedStage b) :
    omegaHaarStagePotential root d (omegaHaarStageTransfer root b d x) = omegaHaarStagePotential root b x :=
  omegaHaarSectorTransfer_nested_preservesPotential b d root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos d)) (omegaHaarBranching_sub_one_pos d)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val (omegaHaarStageChildIncl b d h) (fun _ => rfl)

theorem omegaHaarStageTransfer_comp (root : OmegaNode TreeN.zero) (b d e : TreeN)
    (h : TreeN.PathLE b d) (x : OmegaHaarBalancedStage b) :
    omegaHaarStageTransfer root d e (omegaHaarStageTransfer root b d x) = omegaHaarStageTransfer root b e x := by
  apply Subtype.ext
  exact omegaHaarSectorTransfer_nested_comp_up b d e root root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos d)) (omegaHaarBranching_sub_one_pos d)
    (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos e)) (omegaHaarBranching_sub_one_pos e)
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) x.val (omegaHaarStageChildIncl b d h) (fun _ => rfl)

theorem omegaHaarStageTransfer_injective (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) :
    Function.Injective (omegaHaarStageTransfer root b d) := by
  intro x y he
  apply omegaHaarStagePotential_injective root b
  exact (omegaHaarStageTransfer_preservesPotential root b d h x).symm.trans
    ((congrArg (omegaHaarStagePotential root d) he).trans (omegaHaarStageTransfer_preservesPotential root b d h y))

def OmegaHaarStageFamily : Type := Sigma OmegaHaarBalancedStage

def omegaHaarStageFamilyPotential (root : OmegaNode TreeN.zero) (x : OmegaHaarStageFamily) :
    OmegaNode TreeN.zero → TreeR QStar := omegaHaarStagePotential root x.1 x.2

theorem omegaHaarStageFamily_commonStage_iff (root : OmegaNode TreeN.zero) (x y : OmegaHaarStageFamily) :
    omegaHaarStageFamilyPotential root x = omegaHaarStageFamilyPotential root y ↔
      ∃ d, TreeN.PathLE x.1 d ∧ TreeN.PathLE y.1 d ∧
        omegaHaarStageTransfer root x.1 d x.2 = omegaHaarStageTransfer root y.1 d y.2 := by
  constructor
  · intro he
    let d := TreeN.maxN x.1 y.1
    have hx : TreeN.PathLE x.1 d := TreeN.le_maxN_left x.1 y.1
    have hy : TreeN.PathLE y.1 d := TreeN.le_maxN_right x.1 y.1
    refine ⟨d,hx,hy,?_⟩
    apply omegaHaarStagePotential_injective root d
    exact (omegaHaarStageTransfer_preservesPotential root x.1 d hx x.2).trans
      (he.trans (omegaHaarStageTransfer_preservesPotential root y.1 d hy y.2).symm)
  · intro h
    obtain ⟨d,hx,hy,he⟩ := h
    exact (omegaHaarStageTransfer_preservesPotential root x.1 d hx x.2).symm.trans
      ((congrArg (omegaHaarStagePotential root d) he).trans (omegaHaarStageTransfer_preservesPotential root y.1 d hy y.2))

end Rootless
end LocalStar
