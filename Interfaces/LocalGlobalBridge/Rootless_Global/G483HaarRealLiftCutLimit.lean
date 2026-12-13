import Rootless_Global.G478HaarRealLiftExactEnergy
import Rootless_Global.G457HaarCommonCutDtN
import Rootless_Global.G461HaarFormOperatorRepresentation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarRealLiftMC_cutEnergy_converges (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    TreeR.ConvergesTo (fun H => omegaRealEnergyOn (omegaHaarRealLiftMC b root hq hp X hX z label hl)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) H)) (omegaHaarFormEnergyValue hq hp (cls X)) := by
  let U := omegaHaarRealLiftMC b root hq hp X hX z label hl
  let E := omegaHaarFormEnergyValue hq hp (cls X)
  let q := TreeN.succ (TreeN.succ b)
  obtain ⟨B,hB⟩ := TreeR.archimedean (E + TreeR.ofQ (eps (K := QStar) TreeN.zero))
  intro k
  let l := TreeN.succ (TreeN.succ k)
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform (natCast B) (natCast_nonneg (K := QStar) B) l
  obtain ⟨N,hN⟩ := (omegaHaarFormEnergyValue_stage_converges hq hp X) l
  let n := TreeN.maxN (X.mod j) N
  let A := fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  let e := omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)
  have hn := TreeN.le_maxN_left (X.mod j) N
  have hclose : TreeR.RClose (TreeR.ofQ e) E (eps l) := hN n (TreeN.le_maxN_right (X.mod j) N)
  have hU : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ TreeR.ofQ (natCast B) := by
    intro F hF
    have hE := omegaHaarRealLiftMC_energy_upper b root hq hp X hX z label hl F hF
    have h0 := TreeR.add_le_add_left E (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) TreeN.zero))
    rw [TreeR.ofQ_zero,add_zero] at h0
    exact TreeR.le_trans hE (TreeR.le_trans h0 (TreeR.le_of_lt hB))
  have hA : ∀ F, NodupL F → omegaRealEnergyOn A F ≤ TreeR.ofQ (natCast B) := by
    intro F hF
    change omegaRealEnergyOn (fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)) F ≤ _
    rw [omegaRealEnergyOn_ofQ]
    have h := TreeR.ofQ_le_ofQ ((omegaHaarFiniteLift_energy_pair b root (X.seq n) (hX n) hq z label hl).1 F hF)
    have he := TreeR.add_le_add_left E (TreeR.ofQ_le_ofQ (eps_le_eps (K := QStar) (TreeN.zero_le l)))
    exact TreeR.le_trans h (TreeR.le_trans hclose.1 (TreeR.le_trans he (TreeR.le_of_lt hB)))
  obtain ⟨D,hD⟩ := (omegaHaarLiftCutEnergy_converges b root root (X.seq n) (hX n) hq z label hl) l
  refine ⟨D,fun H hH => ?_⟩
  let F := omegaSectorEdgeCut TreeN.zero root q H
  have hF := omegaSectorEdgeCut_nodup TreeN.zero root q H
  have hc : TreeR.RClose (omegaRealEnergyOn U F) (omegaRealEnergyOn A F) (eps l) :=
    ⟨hj U A F (hA F hF) (omegaHaarRealLiftMC_strong b root hq hp X hX z label hl j n hn F hF),
      hj A U F (hU F hF) (omegaHaarRealLiftMC_stage_difference_reverse b root hq hp X hX z label hl j n hn F hF)⟩
  have ha : TreeR.RClose (omegaRealEnergyOn A F) (TreeR.ofQ e) (eps l) := by
    change TreeR.RClose (omegaRealEnergyOn (fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)) F) _ _
    rw [omegaRealEnergyOn_ofQ]
    exact hD H hH
  have h := TreeR.rclose_trans (TreeR.rclose_trans hc ha) hclose
  apply TreeR.rclose_mono h
  have hs : (eps (K := QStar) l + eps l) + eps l ≤ (eps l + eps l) + (eps l + eps l) :=
    TOField.add_le_add_left _ (le_add_of_nonneg_right (eps_nonneg (K := QStar) l))
  refine le_trans hs ?_
  rw [eps_succ_add (TreeN.succ k),eps_succ_add k]
  exact TOField.le_refl _

theorem omegaHaarRealLift_cutEnergy_converges (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    TreeR.ConvergesTo (fun H => omegaRealEnergyOn (omegaHaarRealLift b root hq hp z label hl x)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) H))
      (omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_cutEnergy_converges b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl

def omegaHaarFormEnergyPairValue {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : Comp (omegaHaarFormNorm q hq hp)) : TreeR QStar :=
  cpair (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp) x) (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp) y)

theorem omegaHaarFormPair_decompose {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : Comp (omegaHaarFormNorm q hq hp)) :
    cpair x y = cpair (omegaHaarFormEmbed hq hp x) (omegaHaarFormEmbed hq hp y) + omegaHaarFormEnergyPairValue hq hp x y := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      let A := MC.transfer (omegaHaarFormNorm_dom hq hp) X
      let B := MC.transfer (omegaHaarFormNorm_dom hq hp) Y
      let C := MC.transfer (omegaHaarEnergyForm_dom_form hq hp) X
      let D := MC.transfer (omegaHaarEnergyForm_dom_form hq hp) Y
      change TreeR.mkR (MC.pairCSeq X Y) = TreeR.mkR (MC.pairCSeq A B) + TreeR.mkR (MC.pairCSeq C D)
      rw [TreeR.add_mk]
      apply TreeR.mkR_sound
      exact TOField.seqEquiv_of_eq (fun _ => rfl)

theorem omegaHaarFormEnergyPair_operator {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y)
    (a c : Comp (omegaHaarFormNorm q hq hp)) (ha : omegaHaarFormEmbed hq hp a = x) :
    omegaHaarFormEnergyPairValue hq hp a c = cpair y (omegaHaarFormEmbed hq hp c) := by
  have hh := omegaHaarTrackedGraph_form_pair hq hp x y h a c ha
  rw [omegaHaarFormPair_decompose hq hp a c,ha,Energy.cpair_add_left x y (omegaHaarFormEmbed hq hp c)] at hh
  exact CRing.add_left_cancel hh

theorem omegaHaarRealLift_operator_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (a : Comp (omegaHaarFormNorm _ hq hp))
    (y : OmegaHaarCompletion _ hq) (ha : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp a))
    (h : OmegaHaarTrackedOperatorGraph hq (omegaHaarFormEmbed hq hp a) y) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarRealLift b root hq hp z label hl a))
      (cpair y (omegaHaarFormEmbed hq hp a)) := by
  have he := omegaHaarFormEnergyPair_operator hq hp _ y h a a rfl
  change omegaHaarFormEnergyValue hq hp a = _ at he
  rw [← he]
  exact omegaHaarRealLift_energy_exact_balanced b root hq hp z label hl a ha

end Rootless
end LocalStar
