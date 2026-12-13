import Rootless_Global.G475HaarLiftEnergyCauchy
import Rootless_Global.G470HaarProjectionFormCompatibility
import Rootless_Global.G0j45EdgewiseLimitUniqueness
import LocalStar.GlobalFiniteEnd

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem omegaHaarWeightedPair_point {q : TreeN} (p : FinPot q) (w : Word (Child q)) :
    omegaHaarWeightedPair p (GlobalOp.pointPot w) = omegaSectorCylinderWeight q (Word.depth w) * p.fn w := by
  let N := TreeN.maxN p.dep (Word.depth w)
  have hp := vanishFrom_mono p.vanishFrom (succ_le_succ' (TreeN.le_maxN_left p.dep (Word.depth w)))
  rw [omegaHaarWeightedPair_on p (GlobalOp.pointPot w) (n := N) hp]
  exact sumL_mul_pt (Tfull q N).nodup ((Tfull_mem N w).mpr (TreeN.le_maxN_right p.dep (Word.depth w))) _

theorem omegaHaarWeightedPair_root {q : TreeN} (p : FinPot q) :
    omegaHaarWeightedPair p (GlobalOp.pointPot ([] : Word (Child q))) = p.fn [] := by
  rw [omegaHaarWeightedPair_point]
  change inv (𝟙 : QStar) * p.fn [] = p.fn []
  rw [inv_one,one_mul]

def omegaHaarFormStageRootCSeq {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) : TOField.CSeq QStar :=
  MC.pairCSeq (MC.transfer (omegaHaarFormNorm_dom hq hp) X)
    (MC.const (omegaHaarWeightedForm q hq) (GlobalOp.pointPot []))

theorem omegaHaarFormStageRootCSeq_values {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) (n : TreeN) :
    (omegaHaarFormStageRootCSeq hq hp X).seq n = (X.seq n).fn [] :=
  omegaHaarWeightedPair_root (X.seq n)

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)

def omegaHaarRealLiftMC : OmegaNode TreeN.zero → TreeR QStar :=
  fun v => omegaGeneralLimitPotential (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod
      (omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl) root v +
    TreeR.mkR (omegaHaarFormStageRootCSeq hq hp X)

theorem omegaHaarRealLiftMC_root :
    omegaHaarRealLiftMC b root hq hp X hX z label hl root = TreeR.mkR (omegaHaarFormStageRootCSeq hq hp X) := by
  unfold omegaHaarRealLiftMC
  rw [omegaGeneralLimitPotential_gauge,zero_add]

theorem omegaHaarRealLiftMC_edge (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarRealLiftMC b root hq hp X hX z label hl) e =
      omegaGeneralLimitGradient (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod
        (omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl) e := by
  unfold omegaHaarRealLiftMC
  rw [omegaRealEdgeDrop_shift]
  exact omegaGeneralLimitPotential_realEdgeDrop _ _ _ root e

theorem omegaHaarRealLiftMC_pointwise (v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v))
      (omegaHaarRealLiftMC b root hq hp X hX z label hl v) := by
  have h₁ := omegaGeneralLimitPotential_converges (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod
    (omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl) root v
  have h₂ := TreeR.ofQ_seq_converges (omegaHaarFormStageRootCSeq hq hp X)
  have h := TreeR.converges_add h₁ h₂
  have he : (fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v +
      -omegaHaarFiniteLift b root (X.seq n) root) + TreeR.ofQ ((omegaHaarFormStageRootCSeq hq hp X).seq n)) =
        fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v) := by
    funext n
    rw [omegaHaarFormStageRootCSeq_values,omegaHaarFiniteLift_root,← TreeR.ofQ_add,LocalStar.sub_add_cancel']
  rw [he] at h
  exact h

theorem omegaHaarRealLiftMC_energyOn_converges (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root (X.seq n)) F))
      (omegaRealEnergyOn (omegaHaarRealLiftMC b root hq hp X hX z label hl) F) := by
  unfold omegaHaarRealLiftMC
  rw [omegaRealEnergyOn_shift,omegaGeneralLimitPotential_realEnergyOn]
  exact omegaGeneral_limitEnergyOn_converges _ _ _ F

theorem omegaHaarRealLiftMC_strong (k n : TreeN) (hn : TreeN.PathLE (X.mod k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => omegaHaarRealLiftMC b root hq hp X hX z label hl v +
      -TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)) F ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let U := fun m => omegaHaarFiniteLift b root (X.seq m)
  let h := omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl
  have he : omegaRealEnergyOn (fun v => omegaHaarRealLiftMC b root hq hp X hX z label hl v +
      -TreeR.ofQ (U n v)) F = omegaGeneralLimitDifferenceEnergyOn U X.mod h n F := by
    unfold omegaRealEnergyOn omegaGeneralLimitDifferenceEnergyOn
    apply SComplex.sumRL_congr F
    intro e _
    unfold omegaRealEdgeCost omegaGeneralLimitDifferenceEdgeCost
    rw [omegaRealEdgeDrop_sub,omegaHaarRealLiftMC_edge,omegaRealEdgeDrop_ofQ]
  rw [he]
  exact omegaGeneral_limitDifferenceEnergyOn_le_eps U X.mod h k n hn F hF

end

theorem omegaHaarRealLiftMC_resp (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (X Y : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
    (hY : ∀ n, OmegaHaarFiniteBalanced (Y.seq n)) (h : MRel _ X Y)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    omegaHaarRealLiftMC b root hq hp X hX z label hl = omegaHaarRealLiftMC b root hq hp Y hY z label hl := by
  apply omegaRealEdgeDrop_eq_of_same_anchor _ _ root
  · rw [omegaHaarRealLiftMC_root,omegaHaarRealLiftMC_root]
    have he := congrArg (fun a => Energy.cpair (omegaHaarFormEmbed hq hp a)
      (Energy.embed (omegaHaarWeightedForm _ hq) (GlobalOp.pointPot []))) ((cls_eq_iff X Y).mpr h)
    exact he
  · intro e
    rw [omegaHaarRealLiftMC_edge,omegaHaarRealLiftMC_edge]
    apply TreeR.mkR_sound
    intro k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun n hn => ?_⟩
    change abs (omegaEdgeDrop TreeN.zero (omegaHaarFiniteLift b root (X.seq n)) e +
      -omegaEdgeDrop TreeN.zero (omegaHaarFiniteLift b root (Y.seq n)) e) ≤ eps k
    have hbound := omegaHaarFiniteLift_difference_bound b root hq hp (X.seq n) (Y.seq n) (hX n) (hY n) z label hl
    have hs := omegaEnergyBound_edge TreeN.zero
      (fun v => omegaHaarFiniteLift b root (X.seq n) v + -omegaHaarFiniteLift b root (Y.seq n) v)
      ((omegaHaarFormNorm _ hq hp).sq ((X.seq n).sub (Y.seq n))) hbound e
    change omegaEdgeDrop TreeN.zero (fun v => omegaHaarFiniteLift b root (X.seq n) v + -omegaHaarFiniteLift b root (Y.seq n) v) e *
      omegaEdgeDrop TreeN.zero (fun v => omegaHaarFiniteLift b root (X.seq n) v + -omegaHaarFiniteLift b root (Y.seq n) v) e ≤ _ at hs
    rw [omegaEdgeDrop_sub_potentials] at hs
    exact Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) (TOField.le_trans hs (hN n hn))

def omegaHaarRealLift (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    Comp (omegaHaarFormNorm _ hq hp) → OmegaNode TreeN.zero → TreeR QStar :=
  Quotient.lift (fun X => omegaHaarRealLiftMC b root hq hp (omegaHaarFormBalanceMC hq hp X)
      (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl)
    (fun _ _ h => omegaHaarRealLiftMC_resp b root hq hp _ _ _ _ (omegaHaarFormBalanceMC_resp hq hp h) z label hl)

end Rootless
end LocalStar
