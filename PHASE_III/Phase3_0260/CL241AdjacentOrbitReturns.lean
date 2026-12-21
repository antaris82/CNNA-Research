import Phase3_0260.CL241AdjacentChildPreparation
import Phase3_0220.CL218NativeCompoundFrame

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitReturns
open Energy SComplex AdjacentBalancedSpan AdjacentOrbitPlane

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "AddV" => omegaHaarCompletion_add
local notation "T" => StarCompression.turn

private theorem differenceAsAdd (u : N) (X Y : H u) :
    D u X Y = AddV u X (S u (-𝟙) Y) := by
  apply omegaHaarCompletion_pair_ext u
  intro V
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

private theorem turnDifference (u : N) (k d : TreeN) (X Y : H u) :
    T u k d (D u X Y) = D u (T u k d X) (T u k d Y) := by
  rw [differenceAsAdd,NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_scale,← differenceAsAdd]

private theorem turnZero (u : N) (k d : TreeN) : T u k d (Z u) = Z u := by
  apply AdjacentConeSupport.turnFixesComplementOfCone
  intro f _
  unfold r164EdgeCoord
  exact omegaHaarCompletion_pair_zero_left u _

theorem balancedPlaneTripleReturn (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘)
    (hq : (omegaRealTwo * omegaRealTwo) * TreeR.ofQ (adjacentWeight k d) = 𝟙) :
    let h := branchFlow u k a
    T u k d (T u k d (T u k d h)) = h := by
  let h := branchFlow u k a
  let g := mixedGap u k d a
  let r := omegaRealTwo * TreeR.ofQ (adjacentWeight k d)
  let W := T u k d
  change W (W (W h)) = h
  have hh : W h = D u (Z u) (S u omegaRealTwo g) := by
    have hTurn := (actualTurnsOnPlane u k d a hkd hsub ha).1
    rw [hq,add_neg_cancel,omegaHaarCompletion_scale_zero] at hTurn
    exact hTurn
  have hg : W g = D u (S u r h) g := (actualTurnsOnPlane u k d a hkd hsub ha).2
  have hr : omegaRealTwo * r = 𝟙 := by
    unfold r
    rw [← mul_assoc,hq]
  dsimp only [W] at hh hg
  have h₂ : W (W h) = D u (S u omegaRealTwo g) h := by
    unfold W
    rw [hh,turnDifference,turnZero,NativeCompoundFrame.turn_scale,hg]
    apply omegaHaarCompletion_pair_ext u
    intro X
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
      omegaHaarCompletion_pair_scale_right,zero_add,left_distrib,mul_neg,← mul_assoc,hr,one_mul]
    rw [LocalStar.neg_sub_eq]
  rw [h₂]
  unfold W
  rw [turnDifference,NativeCompoundFrame.turn_scale,hg,hh]
  apply omegaHaarCompletion_pair_ext u
  intro X
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_scale_right,zero_add,left_distrib,mul_neg,← mul_assoc,hr,one_mul,neg_neg,
    LocalStar.sub_add_cancel']

theorem uniformFlowDoubleReturn (u : N) (k d : TreeN)
    (hkd : TreeN.PathLE k d)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d))) :
    let h := branchFlow u k (fun _ => 𝟙)
    T u k d (T u k d h) = h := by
  obtain ⟨hh,hg⟩ := actualTurnsOnUniformPart u k d hkd hsub
  dsimp only at hh hg ⊢
  rw [hh,turnDifference,hh,NativeCompoundFrame.turn_scale,hg]
  apply omegaHaarCompletion_pair_ext u
  intro X
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_scale_right,zero_add,mul_neg,neg_neg,LocalStar.sub_add_cancel']


theorem turnFixesNarrowDifference (u : N) (k b d : TreeN) (i : J k)
    (hbk : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ b)) →
      InL c (omegaSelectedChildIndices (TreeN.succ k)))
    (hkd : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d))) :
    let v := omegaStep TreeN.zero u i.idx
    let x := D u (p3ckFlowTail u v b) (p3ckFlowTail u v k)
    T u k d x = x := by
  let v := omegaStep TreeN.zero u i.idx
  let x := D u (p3ckFlowTail u v b) (p3ckFlowTail u v k)
  change T u k d x = x
  have hp : omegaHaarCompletion_reminimize u (r249Base u k) x = x :=
    MixedChildProjection.parentFixesWithinChildDifference u k b i hbk
  have hf : StarCompression.star u k d x = x := by
    apply omegaHaarCompletion_pair_ext u
    intro Y
    unfold x
    rw [← StarCompression.star_pair,omegaHaarCompletion_pair_difference_right,
      StarCompression.star_pair,StarCompression.star_pair]
    have hb : StarCompression.star u k d (p3ckFlowTail u v b) =
        D u (p3ckFlowTail u v b) (p3ckFlowTail u v d) :=
      MixedChildProjection.childSumTail u k b d i (fun c h => hkd c (hbk c h))
    have hk : StarCompression.star u k d (p3ckFlowTail u v k) =
        D u (p3ckFlowTail u v k) (p3ckFlowTail u v d) :=
      MixedChildProjection.childSumTail u k k d i hkd
    rw [hb,hk]
    simp only [omegaHaarCompletion_pair_difference_right, neg_add, neg_neg]
    rw [add_add_add_comm,neg_add_cancel,add_zero]
  have hm : D u (S u omegaRealTwo x) x = x := by
    apply omegaHaarCompletion_pair_ext u
    intro Y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
  unfold StarCompression.turn
  rw [hf,hm]
  apply omegaHaarCompletion_pair_ext u
  intro Y
  rw [omegaHaarCompletion_pair_reflection_right,hp,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

end LocalStar.Rootless.AdjacentOrbitReturns
