import Phase3_0083.SectorSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "O" => (omegaHaarCompletion_zero p)
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (S (-𝟙) (r163EdgeUnit p e0))
local notation "L" => (p3bzRadialLimit p root b)
local notation "R" => (D C L)
local notation "a" => (OmegaHaarAnchorIndex.mk root b)
local notation "P" => (omegaHaarCompletion_reminimize p a)
local notation "I" => (r241SectorInput p a)
local notation "cut" => (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)))
local notation "k" => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)))

def P3cgNormalAnnihilator (X : H) : Prop :=
  ∀ v, OmegaSelectedDescendant root A v → E X (p3boMarkedNormal p v A) = 𝟘

private theorem inputDrop (X : H) (f : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (I X) f = coord X f := by
  unfold r241SectorInput
  rw [omegaPinnedRealRebase_edgeDrop,← r164EdgeCoord_drop]

theorem p3cg_zero_incoming_annihilator_fixed (X : H) (hS : P3cgSupported p root b X)
    (hN : P3cgNormalAnnihilator p root b X) (h0 : coord X e0 = 𝟘) : P X = X := by
  apply (p3cf_reminimize_fixed_iff_flow p a X).mpr
  constructor
  · intro f hf
    rw [inputDrop]
    by_cases he : f = e0
    · rw [he]; exact h0
    · exact hS f (fun h => by
        cases h with
        | inl h => exact he h
        | inr h => obtain ⟨n,hn⟩ := h; exact hf n hn)
  · intro v
    unfold omegaRealSelectedNodeKirchhoff
    rw [inputDrop]
    have he : SComplex.sumRL A (fun c => omegaRealEdgeDrop (I X) (v,c)) =
        SComplex.sumRL A (fun c => coord X (v,c)) :=
      SComplex.sumRL_congr A (fun c _ => inputDrop p root b X (v,c))
    rw [he]
    cases p3cg_selected_decision root b v with
    | inl hv =>
      have h := hN v hv
      rw [p3bx_marked_pair_formula] at h
      unfold omegaMarkedStarEdges at h
      rw [SComplex.sumRL_mapL,add_comm] at h
      exact (CRing.eq_of_add_neg_eq_zero h).symm
    | inr hv =>
      have hin : coord X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) = 𝟘 := by
        apply hS
        intro h
        cases h with
        | inl h =>
          have hh := congrArg (fun f : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero f.1 f.2) h
          change omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) =
            omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) at hh
          rw [omegaStep_parent,omegaStep_parent] at hh
          apply hv
          rw [hh]
          exact OmegaSelectedDescendant.origin
        | inr h =>
          obtain ⟨n,hn⟩ := h
          have hh := (p3cg_cut_endpoints root b _ n hn).2
          change OmegaSelectedDescendant root A (omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)) at hh
          rw [omegaStep_parent] at hh
          exact hv hh
      rw [hin]
      apply Eq.symm
      apply SComplex.sumRL_eq_zero
      intro c _
      by_cases hc : (v,c) = e0
      · rw [hc]; exact h0
      · apply hS
        intro h
        cases h with
        | inl h => exact hc h
        | inr h => obtain ⟨n,hn⟩ := h; exact hv (p3cg_cut_endpoints root b (v,c) n hn).1

theorem p3cg_residual_incoming : coord R e0 = TreeR.ofQ (-k) := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,r163EdgeUnit_pair_self,mul_one]
  change -𝟙 + -coord L e0 = _
  rw [p3cb_radial_limit_incoming,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_neg,← TreeR.ofQ_add,neg_add]

theorem p3cg_residual_kernel : P R = O := by
  rw [omegaHaarCompletion_reminimize_difference,p3ce_reminimize_cone_zero,p3ce_radial_reminimize_zero]
  exact (omegaHaarCompletion_difference_zero_iff p O O).mpr rfl

def p3cgRadialCoeff (X : H) : TreeR QStar := TreeR.ofQ (inv (-k)) * coord X e0

private theorem reciprocal : TreeR.ofQ (inv (-k)) * TreeR.ofQ (-k) = 𝟙 := by
  have hn : (-k : QStar) ≠ 𝟘 := by
    intro h
    apply omegaNoteArity_branching_den_ne_zero b
    have hh := congrArg (fun t : QStar => -t) h
    rw [neg_neg,neg_zero] at hh
    exact hh
  rw [← TreeR.ofQ_mul,LocalStar.inv_mul_self hn,TreeR.ofQ_one]

theorem p3cg_radial_coeff_matches (X : H) : coord (S (p3cgRadialCoeff p root b X) R) e0 = coord X e0 := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left]
  change p3cgRadialCoeff p root b X * coord R e0 = coord X e0
  rw [p3cg_residual_incoming,p3cgRadialCoeff,mul_right_comm,reciprocal,one_mul]

theorem p3cg_annihilator_split (X : H) (hS : P3cgSupported p root b X)
    (hN : P3cgNormalAnnihilator p root b X) :
    X = omegaHaarCompletion_add p (P X) (S (p3cgRadialCoeff p root b X) R) := by
  let T := S (p3cgRadialCoeff p root b X) R
  let Y := D X T
  have hs : P3cgSupported p root b Y := by
    intro f hf
    unfold Y r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left]
    change coord X f + - E T (r163EdgeUnit p f) = 𝟘
    unfold T
    rw [omegaHaarCompletion_pair_scale_left]
    change coord X f + -(p3cgRadialCoeff p root b X * coord R f) = 𝟘
    rw [hS f hf,p3cg_residual_supported p root b f hf,mul_zero,neg_zero,add_zero]
  have hn : P3cgNormalAnnihilator p root b Y := by
    intro v hv
    unfold Y T
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      hN v hv,p3cb_radial_residual_selected_normal p root b v hv,mul_zero,neg_zero,add_zero]
  have hz : coord Y e0 = 𝟘 := by
    unfold Y r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left]
    change coord X e0 + -coord T e0 = 𝟘
    rw [show coord T e0 = coord X e0 from p3cg_radial_coeff_matches p root b X,add_neg_cancel]
  have hy : P Y = Y := p3cg_zero_incoming_annihilator_fixed p root b Y hs hn hz
  have ht : P T = O := by
    unfold T
    rw [omegaHaarCompletion_reminimize_scale,p3cg_residual_kernel,omegaHaarCompletion_scale_zeroVector]
  have hp : Y = P X := by
    rw [← hy]
    unfold Y
    rw [omegaHaarCompletion_reminimize_difference,ht]
    apply omegaHaarCompletion_pair_ext p
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_add_right,← hp]
  change E Z X = E Z (D X T) + E Z T
  rw [omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem p3cg_kernel_annihilator_line (X : H) (hS : P3cgSupported p root b X)
    (hN : P3cgNormalAnnihilator p root b X) (hP : P X = O) :
    X = S (p3cgRadialCoeff p root b X) R := by
  have h := p3cg_annihilator_split p root b X hS hN
  rw [hP,omegaHaarCompletion_zero_add] at h
  exact h

theorem p3cg_kernel_annihilator_zero (X : H) (hS : P3cgSupported p root b X)
    (hN : P3cgNormalAnnihilator p root b X) (hP : P X = O) (h0 : coord X e0 = 𝟘) : X = O :=
  (p3cg_zero_incoming_annihilator_fixed p root b X hS hN h0).symm.trans hP

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.P3cgNormalAnnihilator
#print axioms LocalStar.Rootless.p3cg_zero_incoming_annihilator_fixed
#print axioms LocalStar.Rootless.p3cg_residual_incoming
#print axioms LocalStar.Rootless.p3cg_residual_kernel
#print axioms LocalStar.Rootless.p3cgRadialCoeff
#print axioms LocalStar.Rootless.p3cg_radial_coeff_matches
#print axioms LocalStar.Rootless.p3cg_annihilator_split
#print axioms LocalStar.Rootless.p3cg_kernel_annihilator_line
#print axioms LocalStar.Rootless.p3cg_kernel_annihilator_zero
