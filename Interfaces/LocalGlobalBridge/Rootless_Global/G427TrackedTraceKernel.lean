import Rootless_Global.G426TrackedCylinderTrace
import Rootless_Global.G399LocalNullTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaPotentialCylinderCode_sq (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (axis : TreeN) (root : OmegaNode axis) (U : OmegaNode axis → QStar) :
    (omegaHaarWeightedForm q hq).sq (omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root U)) =
      omegaSectorCylinderMean q n (fun w => U (omegaSelectedWordNode axis root w) * U (omegaSelectedWordNode axis root w)) := by
  let C := omegaPotentialCylinderCode q n axis root U
  change omegaHaarWeightedPair (omegaCylinderCodePot hq C) (omegaCylinderCodePot hq C) = _
  rw [omegaCylinderCodePot_pair hq C C,omegaFiniteCylinderPair_self hq]
  unfold omegaCylinderLevelPair
  change omegaCylinderPair q n (omegaCylinderLevelExtend q n C.data) (omegaCylinderLevelExtend q n C.data) = _
  let f := fun w : Word (Child q) => U (omegaSelectedWordNode axis root w)
  have h := omegaCylinderLevelExtend_restrict_at q n f
  exact omegaCylinderPair_eq_of_level q n _ _ f f h h

theorem omegaPotentialCylinderTrace_norm_zero_iff (b : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar) (hM : omegaEnergyBound TreeN.zero U M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    cnorm2 (omegaPotentialCylinderTrace b TreeN.zero root U M hM h0 hp) = 𝟘 ↔
      OmegaSelectedRationalMeanSquareNull root (TreeN.succ (TreeN.succ b)) U := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let X := omegaPotentialCylinderTraceMC b TreeN.zero root U M hM h0 hp
  have hs : ∀ n, (MC.pairCSeq X X).seq n = omegaSectorCylinderMean q n
      (fun w => U (omegaSelectedWordNode TreeN.zero root w) * U (omegaSelectedWordNode TreeN.zero root w)) :=
    fun n => omegaPotentialCylinderCode_sq q n hq TreeN.zero root U
  constructor
  · intro h
    intro k
    have he := mkR_exact (a := MC.pairCSeq X X) (b := constSeq 𝟘) h k
    obtain ⟨N,hN⟩ := he
    refine ⟨N,fun n hn => ?_⟩
    have h' := hN n hn
    rw [show (constSeq (𝟘 : QStar)).seq n = 𝟘 from rfl, neg_zero,add_zero,hs n] at h'
    exact le_trans (le_abs_self _) h'
  · intro h
    change mkR (MC.pairCSeq X X) = mkR (constSeq 𝟘)
    apply mkR_sound
    intro k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun n hn => ?_⟩
    change abs ((MC.pairCSeq X X).seq n + -𝟘) ≤ eps k
    rw [neg_zero,add_zero,abs_of_zero_le (show 𝟘 ≤ (MC.pairCSeq X X).seq n from
      (omegaHaarWeightedForm q hq).nonneg (X.seq n)),hs n]
    exact hN n hn

theorem omegaPotentialCylinderTrace_zero_iff (b : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar) (hM : omegaEnergyBound TreeN.zero U M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b TreeN.zero root U M hM h0 hp = Comp.zero _ ↔
      OmegaSelectedRationalMeanSquareNull root (TreeN.succ (TreeN.succ b)) U :=
  (cpair_self_eq_zero (omegaPotentialCylinderTraceMC b TreeN.zero root U M hM h0 hp)).symm.trans
    (omegaPotentialCylinderTrace_norm_zero_iff b root U M hM h0 hp)

theorem omegaPotentialCylinderTrace_kernel (root anchor : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar) (hM : omegaEnergyBound TreeN.zero U M) (h0 : 𝟘 ≤ M)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (c d : TreeN) (hne : c ≠ d)
    (hc : InL c (omegaSelectedChildIndices (TreeN.succ b))) (hd : InL d (omegaSelectedChildIndices (TreeN.succ b)))
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaSelectedSideConstant root (omegaSelectedChildIndices (TreeN.succ b)) U)
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k)) :
    omegaPotentialCylinderTrace b TreeN.zero root U M hM h0 hp = Comp.zero _ ↔
      OmegaSelectedRationalDense root (omegaSelectedChildIndices (TreeN.succ b)) U :=
  (omegaPotentialCylinderTrace_zero_iff b root U M hM h0 hp).trans
    (omegaSelectedRationalNull_iff_dense root anchor (TreeN.succ b) hp U ha hz c d hne hc hd hout hside htail)

def OmegaHaarTrackedBoundary (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) : Prop :=
  ∃ X : MC (omegaHaarWeightedForm q hq), cls X = x ∧
    ∃ C : TreeN → OmegaFiniteCylinderCode q, ∀ n, FinPot.Eqv (X.seq n) (omegaCylinderCodePot hq (C n))

theorem omegaPotentialCylinderTrace_boundary (b : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    OmegaHaarTrackedBoundary _ _ (omegaPotentialCylinderTrace b axis root U M hM h0 hp) :=
  ⟨omegaPotentialCylinderTraceMC b axis root U M hM h0 hp,rfl,
    fun n => omegaPotentialCylinderCode _ n axis root U,fun _ => FinPot.Eqv.refl _⟩

end Rootless
end LocalStar
