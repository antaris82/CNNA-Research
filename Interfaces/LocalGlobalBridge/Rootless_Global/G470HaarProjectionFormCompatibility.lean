import Rootless_Global.G469HaarOrthogonalBalance
import Rootless_Global.G462HaarProjectedOperatorBudget

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarBalancePot_multiplier {q : TreeN} (s : TreeN → QStar) (p : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot (omegaHaarLevelMultiplier s p)) (omegaHaarLevelMultiplier s (omegaHaarBalancePot p)) := by
  intro w
  cases w with
  | nil => rfl
  | cons c u =>
    let a := s (TreeN.succ (Word.depth u))
    have hm : omegaCylinderMean q (omegaHaarLevelMultiplier s p).fn u = a * omegaCylinderMean q p.fn u := by
      unfold omegaCylinderMean
      change inv (natCast q) * FinSum.sumC q (fun d => a * p.fn (d::u)) = a * (inv (natCast q) * FinSum.sumC q (fun d => p.fn (d::u)))
      rw [FinSum.sumC_mul_left q a (fun d => p.fn (d::u))]
      exact mul_left_comm _ _ _
    change a * p.fn (c::u) + -omegaCylinderMean q (omegaHaarLevelMultiplier s p).fn u = a * (p.fn (c::u) + -omegaCylinderMean q p.fn u)
    rw [hm,left_distrib,mul_neg]

theorem omegaHaarBalancePot_spectral {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot (omegaHaarSpectralPot p)) (omegaHaarSpectralPot (omegaHaarBalancePot p)) := by
  intro w
  cases w with
  | nil => rfl
  | cons c u =>
    let a := omegaHaarEnergyRate q (Word.depth u)
    have hm : omegaCylinderMean q (omegaHaarSpectralPot p).fn u = a * omegaCylinderMean q p.fn u := by
      unfold omegaCylinderMean
      change inv (natCast q) * FinSum.sumC q (fun d => a * p.fn (d::u)) = a * (inv (natCast q) * FinSum.sumC q (fun d => p.fn (d::u)))
      rw [FinSum.sumC_mul_left q a (fun d => p.fn (d::u))]
      exact mul_left_comm _ _ _
    change a * p.fn (c::u) + -omegaCylinderMean q (omegaHaarSpectralPot p).fn u = a * (p.fn (c::u) + -omegaCylinderMean q p.fn u)
    rw [hm,left_distrib,mul_neg]

theorem omegaHaarBalanceProjection_multiplier {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x : OmegaHaarCompletion q hq) :
    omegaHaarBalanceProjection hq (omegaHaarCompletedMultiplier hq s hs x) =
      omegaHaarCompletedMultiplier hq s hs (omegaHaarBalanceProjection hq x) := by
  induction x using Quotient.ind with
  | _ X =>
    change cls (omegaHaarBalanceMC hq (omegaHaarLevelMultiplierMC hq s hs X)) =
      cls (omegaHaarLevelMultiplierMC hq s hs (omegaHaarBalanceMC hq X))
    exact omegaCompletion_cls_eq_of_pointwise_eqv _ _ (fun n => omegaHaarBalancePot_multiplier s (X.seq n))

theorem omegaHaarBalanceProjection_resolvent {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq) :
    omegaHaarBalanceProjection hq (omegaHaarResolvent hq hp x) = omegaHaarResolvent hq hp (omegaHaarBalanceProjection hq x) :=
  omegaHaarBalanceProjection_multiplier hq (omegaHaarResolventFactor q) (omegaHaarResolventFactor_sq_le q hq hp) x

theorem omegaHaarBalanceProjection_depthCut {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN) (x : OmegaHaarCompletion q hq) :
    omegaHaarBalanceProjection hq (omegaHaarDepthCut hq H x) = omegaHaarDepthCut hq H (omegaHaarBalanceProjection hq x) :=
  omegaHaarBalanceProjection_multiplier hq (omegaHaarDepthCutFactor H) (omegaHaarDepthCutFactor_sq_le H) x

theorem omegaHaarBalancePot_energy_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p r : FinPot q) :
    omegaHaarFiniteEnergyPair (omegaHaarBalancePot p) r = omegaHaarFiniteEnergyPair p (omegaHaarBalancePot r) := by
  change omegaHaarWeightedPair (omegaHaarSpectralPot (omegaHaarBalancePot p)) r = omegaHaarWeightedPair (omegaHaarSpectralPot p) (omegaHaarBalancePot r)
  exact (omegaHaarWeightedPair_congr (omegaHaarBalancePot_spectral p).symm (FinPot.Eqv.refl r)).trans
    (omegaHaarBalancePot_symmetric hq (omegaHaarSpectralPot p) r)

theorem omegaHaarBalancePot_form_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p r : FinPot q) :
    (omegaHaarFormNorm q hq hp).form (omegaHaarBalancePot p) r = (omegaHaarFormNorm q hq hp).form p (omegaHaarBalancePot r) := by
  change omegaHaarWeightedPair (omegaHaarBalancePot p) r + omegaHaarFiniteEnergyPair (omegaHaarBalancePot p) r =
    omegaHaarWeightedPair p (omegaHaarBalancePot r) + omegaHaarFiniteEnergyPair p (omegaHaarBalancePot r)
  rw [omegaHaarBalancePot_symmetric hq p r,omegaHaarBalancePot_energy_symmetric hq p r]

theorem omegaHaarBalancePot_form_pythagoras {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    (omegaHaarFormNorm q hq hp).sq p = (omegaHaarFormNorm q hq hp).sq (omegaHaarBalancePot p) +
      (omegaHaarFormNorm q hq hp).sq (p.sub (omegaHaarBalancePot p)) := by
  let Q := omegaHaarFormNorm q hq hp
  let r := omegaHaarBalancePot p
  have hid : FinPot.Eqv (omegaHaarBalancePot r) r := omegaHaarBalancePot_idempotent hq p
  have he : Q.form p r = Q.sq r :=
    ((omegaHaarBalancePot_form_symmetric hq hp p r).trans (Q.congr (FinPot.Eqv.refl p) hid)).symm
  have hs : Q.sq (p.sub r) = Q.sq p + -Q.sq r := by
    rw [Q.sq_sub p r,he]
    exact LocalStar.sub_add_cancel' (Q.sq p + -Q.sq r) (Q.sq r)
  change Q.sq p = Q.sq r + Q.sq (p.sub r)
  rw [hs,← add_assoc (Q.sq r) (Q.sq p) (-Q.sq r),add_comm (Q.sq r) (Q.sq p),
    add_assoc (Q.sq p) (Q.sq r) (-Q.sq r),add_neg_cancel,add_zero]

theorem omegaHaarBalancePot_form_sq_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    (omegaHaarFormNorm q hq hp).sq (omegaHaarBalancePot p) ≤ (omegaHaarFormNorm q hq hp).sq p := by
  rw [omegaHaarBalancePot_form_pythagoras hq hp p]
  exact le_add_of_nonneg_right ((omegaHaarFormNorm q hq hp).sq_nonneg (p.sub (omegaHaarBalancePot p)))

def omegaHaarFormBalanceMC {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) : MC (omegaHaarFormNorm q hq hp) where
  seq := fun n => omegaHaarBalancePot (X.seq n)
  mod := X.mod
  cauchy := by
    intro k i j hi hj
    let Q := omegaHaarFormNorm q hq hp
    change Q.sq ((omegaHaarBalancePot (X.seq i)).sub (omegaHaarBalancePot (X.seq j))) ≤ _
    rw [Q.sq_congr (omegaHaarBalancePot_sub (X.seq i) (X.seq j)).symm]
    exact le_trans (omegaHaarBalancePot_form_sq_le hq hp ((X.seq i).sub (X.seq j))) (X.cauchy k i j hi hj)

theorem omegaHaarFormBalanceMC_resp {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) {X Y : MC (omegaHaarFormNorm q hq hp)}
    (h : MRel _ X Y) : MRel _ (omegaHaarFormBalanceMC hq hp X) (omegaHaarFormBalanceMC hq hp Y) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  let Q := omegaHaarFormNorm q hq hp
  change Q.sq ((omegaHaarBalancePot (X.seq n)).sub (omegaHaarBalancePot (Y.seq n))) ≤ _
  rw [Q.sq_congr (omegaHaarBalancePot_sub (X.seq n) (Y.seq n)).symm]
  exact le_trans (omegaHaarBalancePot_form_sq_le hq hp ((X.seq n).sub (Y.seq n))) (hN n hn)

def omegaHaarFormBalanceProjection {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : Comp (omegaHaarFormNorm q hq hp) → Comp (omegaHaarFormNorm q hq hp) :=
  Quotient.lift (fun X => cls (omegaHaarFormBalanceMC hq hp X))
    (fun _ _ h => (cls_eq_iff _ _).mpr (omegaHaarFormBalanceMC_resp hq hp h))

theorem omegaHaarFormBalanceProjection_embed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x) = omegaHaarBalanceProjection hq (omegaHaarFormEmbed hq hp x) := by
  induction x using Quotient.ind with
  | _ X =>
    let h := omegaHaarFormNorm_dom hq hp
    change cls (MC.transfer h (omegaHaarFormBalanceMC hq hp X)) =
      cls (omegaHaarBalanceMC hq (MC.transfer h X))
    exact cls_eq_of_seq (fun _ => rfl)

theorem omegaHaarFormEmbed_balanced_iff_tracked {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : Comp (omegaHaarFormNorm q hq hp)) :
    OmegaHaarTrackedBoundary q hq (omegaHaarFormEmbed hq hp x) ↔ OmegaHaarTrackedFormDomain hq hp (omegaHaarFormEmbed hq hp x) := by
  constructor
  · intro h
    have he : omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x) = omegaHaarFormEmbed hq hp x :=
      (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ h)
    clear h
    revert he
    induction x using Quotient.ind with
    | _ X =>
      intro he
      exact ⟨omegaHaarFormBalanceMC hq hp X,he,fun n => omegaHaarBalancePot_balanced hq (X.seq n)⟩
  · exact omegaHaarTrackedFormDomain_boundary hq hp _

end Rootless
end LocalStar
