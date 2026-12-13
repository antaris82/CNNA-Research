import Rootless_Global.G480HaarRealCylinderTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRationalCylinderTrace_real_compat (b : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    OmegaRealCylinderTraceOf (natCast_pos (TreeN.zero_lt_succ _)) root (fun v => TreeR.ofQ (U v))
      (omegaPotentialCylinderTrace b TreeN.zero root U M hM (omegaEnergyBound_nonneg _ _ _ hM) hpos) := by
  let q := TreeN.succ (TreeN.succ b)
  let hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let X := omegaPotentialCylinderTraceMC b TreeN.zero root U M hM (omegaEnergyBound_nonneg _ _ _ hM) hpos
  intro k
  refine ⟨X.mod k,fun H hH => ?_⟩
  let f := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  refine ⟨f,?_,?_⟩
  · exact Energy.density X k H hH
  · have he : (fun w => TreeR.ofQ (U (omegaSelectedWordNode TreeN.zero root w)) + -TreeR.ofQ (f w)) =
        (fun _ : Word (Child q) => (𝟘 : TreeR QStar)) := by
      funext w
      exact add_neg_cancel _
    rw [he,omegaRealCylinderPair_constant q H hq,mul_zero]
    exact TreeR.ofQ_le_ofQ (epsq_nonneg' k)

theorem omegaHaarRealLiftMC_trace (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaRealCylinderTraceOf hq root (omegaHaarRealLiftMC b root hq hp X hX z label hl)
      (omegaHaarFormEmbed hq hp (cls X)) := by
  let q := TreeN.succ (TreeN.succ b)
  let Y := MC.transfer (omegaHaarFormNorm_dom hq hp) X
  intro k
  let l := TreeN.succ k
  obtain ⟨N,hN⟩ := omegaHaarRealLiftMC_cylinder_stage_uniform b root hq hp hpos X hX z label hl (k+k)
  let n := TreeN.maxN N (Y.mod l)
  let U := omegaHaarFiniteLift b root (X.seq n)
  let M := omegaHaarCoefficientEnergy b (X.seq n)
  have hM : omegaEnergyBound TreeN.zero U M := (omegaHaarFiniteLift_energy b root (X.seq n) (hX n) z label hl).1
  let Z := omegaPotentialCylinderTraceMC b TreeN.zero root U M hM (omegaEnergyBound_nonneg _ _ _ hM) hpos
  have ht : cls Z = Energy.embed (omegaHaarWeightedForm q hq) (X.seq n) :=
    omegaHaarFiniteLift_trace b root (X.seq n) (hX n) z label hl M hM hpos
  refine ⟨Z.mod l,fun H hH => ?_⟩
  let f := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  refine ⟨f,?_,?_⟩
  · have ha : cdist2 (omegaHaarFormEmbed hq hp (cls X)) (Energy.embed (omegaHaarWeightedForm q hq) (X.seq n)) ≤
        TreeR.ofQ (epsq l) := Energy.density Y l n (TreeN.le_maxN_right N (Y.mod l))
    have hb : cdist2 (cls Z) (omegaRealTraceCylinderEmbed hq H f) ≤ TreeR.ofQ (epsq l) :=
      Energy.density Z l H hH
    rw [ht] at hb
    exact Energy.cdist2_tri_eps (k := k) ha hb
  · have h := hN n (TreeN.le_maxN_left N (Y.mod l)) H
    rw [eps_add] at h
    exact h

theorem omegaHaarRealLift_trace_projected (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    OmegaRealCylinderTraceOf hq root (omegaHaarRealLift b root hq hp z label hl x)
      (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_trace b root hq hp hpos _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl

theorem omegaHaarRealLift_trace_balanced (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (hx : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x)) :
    OmegaRealCylinderTraceOf hq root (omegaHaarRealLift b root hq hp z label hl x) (omegaHaarFormEmbed hq hp x) := by
  have he : omegaHaarFormBalanceProjection hq hp x = x := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ hx)
  have h := omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
  rw [he] at h
  exact h

theorem omegaHaarRealLift_trace_iff (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (y : OmegaHaarCompletion _ hq) :
    OmegaRealCylinderTraceOf hq root (omegaHaarRealLift b root hq hp z label hl x) y ↔
      y = omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x) := by
  have h := omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x
  constructor
  · intro hy
    exact omegaRealCylinderTrace_unique hq root _ _ _ hy h
  · intro hy
    rw [hy]
    exact h

theorem omegaHaarRealLift_injective_balanced (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x y : Comp (omegaHaarFormNorm _ hq hp))
    (hx : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x))
    (hy : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp y))
    (he : omegaHaarRealLift b root hq hp z label hl x = omegaHaarRealLift b root hq hp z label hl y) : x = y := by
  apply omegaHaarFormEmbed_injective hq hp
  have ha := omegaHaarRealLift_trace_balanced b root hq hp hpos z label hl x hx
  have hb := omegaHaarRealLift_trace_balanced b root hq hp hpos z label hl y hy
  rw [he] at ha
  exact omegaRealCylinderTrace_unique hq root _ _ _ ha hb

end Rootless
end LocalStar
