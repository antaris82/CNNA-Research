import Rootless_Global.G500RealTraceStability

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
local notation "q" => TreeN.succ (TreeN.succ b)
local notation "Q" => omegaHaarWeightedForm q hq
local notation "P" => omegaHaarFormNorm q hq hp
local notation "L" => (fun p v => TreeR.ofQ (omegaHaarFiniteLift b root p v))
include hp hpos

theorem omegaHaarFiniteLift_realTrace (p : FinPot q) (hb : OmegaHaarFiniteBalanced p) :
    OmegaRealCylinderTraceOf hq root (L p) (Energy.embed Q p) := by
  let x := Energy.embed P p
  have he : omegaHaarFormEmbed hq hp x = Energy.embed Q p := transfer_embed (omegaHaarFormNorm_dom hq hp) p
  have ht : OmegaHaarTrackedBoundary q hq (omegaHaarFormEmbed hq hp x) := by
    rw [he]
    exact omegaHaarTrackedFormDomain_boundary hq hp _ (omegaHaarTrackedFormDomain_finite hq hp p hb)
  have h := omegaHaarRealLift_trace_balanced b root hq hp hpos TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x ht
  rw [he,omegaHaarRealLift_finite b root hq hp TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) p hb] at h
  exact h

theorem omegaHaarFiniteTrace_energy_le (p : FinPot q) (hb : OmegaHaarFiniteBalanced p)
    (W : OmegaNode TreeN.zero → TreeR QStar) (hW : OmegaRealCylinderTraceOf hq root W (Energy.embed Q p))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M) :
    TreeR.ofQ (omegaHaarFiniteEnergyPair p p) ≤ M := by
  let x := Energy.embed P p
  have he : omegaHaarFormEmbed hq hp x = Energy.embed Q p := transfer_embed (omegaHaarFormNorm_dom hq hp) p
  have ht : OmegaHaarTrackedBoundary q hq (omegaHaarFormEmbed hq hp x) := by
    rw [he]
    exact omegaHaarTrackedFormDomain_boundary hq hp _ (omegaHaarTrackedFormDomain_finite hq hp p hb)
  have hf : omegaHaarFormBalanceProjection hq hp x = x := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ ht)
  have hW' : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
    rw [hf,he]
    exact hW
  have h := omegaHaarRealLift_globalMinimum_withoutAuxiliaryParameters b root hq hp hpos x W hW' M hM
  rw [hf] at h
  change cnorm2 (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp) (Energy.embed P p)) ≤ M at h
  rw [Energy.transfer_embed] at h
  change cpair (Energy.embed (omegaHaarEnergyForm q hq hp) p) (Energy.embed (omegaHaarEnergyForm q hq hp) p) ≤ M at h
  rw [Energy.cpair_embed] at h
  exact h

theorem omegaHaarFiniteTrace_difference (p r : FinPot q) (hb : OmegaHaarFiniteBalanced p) (hr : OmegaHaarFiniteBalanced r)
    (W Z : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (Energy.embed Q p))
    (hZ : OmegaRealCylinderTraceOf hq root Z (Energy.embed Q r)) :
    OmegaRealCylinderTraceOf hq root (fun v => W v + -Z v) (Energy.embed Q (p.sub r)) := by
  let A := L p
  let B := L r
  let D := fun v => W v + -A v
  let E := fun v => Z v + -B v
  let C := L (p.sub r)
  have hD : OmegaSelectedRealMeanSquareNull root q D := omegaRealCylinderTrace_same_null hq root W A _ hW
    (omegaHaarFiniteLift_realTrace b root hq hp hpos p hb)
  have hE : OmegaSelectedRealMeanSquareNull root q E := omegaRealCylinderTrace_same_null hq root Z B _ hZ
    (omegaHaarFiniteLift_realTrace b root hq hp hpos r hr)
  have hN := omegaRealMeanSquareNull_sub hq root D E hD hE
  have hbal : OmegaHaarFiniteBalanced (p.sub r) := omegaHaarFiniteBalanced_add p r.neg hb (omegaHaarFiniteBalanced_neg r hr)
  have hC : OmegaRealCylinderTraceOf hq root C (Energy.embed Q (p.sub r)) :=
    omegaHaarFiniteLift_realTrace b root hq hp hpos (p.sub r) hbal
  have ht := omegaRealCylinderTrace_add_null hq root C (fun v => D v + -E v) _ hC hN
  have he : (fun v => C v + (D v + -E v)) = fun v => W v + -Z v := by
    funext v
    have hc : C v = A v + -B v := by
      dsimp only [C,A,B]
      rw [omegaHaarFiniteLift_sub,TreeR.ofQ_add,TreeR.ofQ_neg]
    rw [hc]
    dsimp only [D,E]
    rw [neg_add,neg_neg,add_add_add_comm (A v) (-B v) (W v + -A v) (-Z v + B v)]
    rw [add_comm (A v) (W v + -A v),LocalStar.sub_add_cancel']
    rw [add_comm (-Z v) (B v),← add_assoc (-B v) (B v) (-Z v),neg_add_cancel,zero_add]
  rw [he] at ht
  exact ht

theorem omegaHaarFiniteTrace_difference_energy_le (p r : FinPot q) (hb : OmegaHaarFiniteBalanced p) (hr : OmegaHaarFiniteBalanced r)
    (W Z : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (Energy.embed Q p))
    (hZ : OmegaRealCylinderTraceOf hq root Z (Energy.embed Q r))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => W v + -Z v) F ≤ M) :
    TreeR.ofQ (omegaHaarFiniteEnergyPair (p.sub r) (p.sub r)) ≤ M :=
  omegaHaarFiniteTrace_energy_le b root hq hp hpos (p.sub r)
    (omegaHaarFiniteBalanced_add p r.neg hb (omegaHaarFiniteBalanced_neg r hr)) _
    (omegaHaarFiniteTrace_difference b root hq hp hpos p r hb hr W Z hW hZ) M hM

end

end Rootless
end LocalStar
