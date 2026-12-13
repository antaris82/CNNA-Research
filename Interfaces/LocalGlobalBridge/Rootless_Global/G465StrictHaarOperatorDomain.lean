import Rootless_Global.G464HaarSeriesFormWitness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaBinaryHaarSeriesPot_spectral_eps (H : TreeN) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaBinaryHaarSeriesPot (fun n => eps n) H))
      (omegaBinaryHaarSeriesPot (fun _ => 𝟙) H) := by
  intro w
  change omegaHaarWordRate (TreeN.succ TreeN.one) w * (omegaBinaryHaarSeriesPot (fun n => eps n) H).fn w =
    (omegaBinaryHaarSeriesPot (fun _ => 𝟙) H).fn w
  cases TreeN.le_or_lt (Word.depth w) H with
  | inl hw =>
    rw [omegaBinaryHaarSeriesPot_value_below (fun n => eps n) H w hw,
      omegaBinaryHaarSeriesPot_value_below (fun _ => 𝟙) H w hw]
    cases w with
    | nil => exact zero_mul _
    | cons c u =>
      change omegaHaarEnergyRate (TreeN.succ TreeN.one) (Word.depth u) *
        (if c.idx = TreeN.zero then eps (Word.depth u) else -eps (Word.depth u)) =
        (if c.idx = TreeN.zero then 𝟙 else -𝟙)
      rw [omegaBinaryHaarRate_exact]
      by_cases hc : c.idx = TreeN.zero
      · simp only [ite_eq_left hc,natCast_twoPow_mul_eps]
      · simp only [ite_eq_right hc,mul_neg,natCast_twoPow_mul_eps]
  | inr hw =>
    rw [omegaBinaryHaarSeriesPot_vanish (fun n => eps n) H w (TreeN.succ_le_of_lt hw),
      omegaBinaryHaarSeriesPot_vanish (fun _ => 𝟙) H w (TreeN.succ_le_of_lt hw),mul_zero]

theorem omegaBinaryHaarSeriesUnit_norm (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) (H : TreeN) :
    (omegaHaarWeightedForm _ hq).sq (omegaBinaryHaarSeriesPot (fun _ => 𝟙) H) = natCast H := by
  let Q := omegaHaarWeightedForm (TreeN.succ TreeN.one) hq
  induction H with
  | nil =>
    change Q.sq (omegaBinaryHaarSeriesPot (fun _ => 𝟙) TreeN.zero) = 𝟘
    exact (Q.sq_congr (omegaBinaryHaarSeriesPot_zero _)).trans
      (omegaHaarWeightedPair_zero_of_product _ _ (fun _ => zero_mul _))
  | cons c n ih =>
    cases c
    change Q.sq (omegaBinaryHaarSeriesPot (fun _ => 𝟙) (TreeN.succ n)) = natCast (TreeN.succ n)
    rw [omegaBinarySeries_sq_step Q _ (omegaBinarySeriesLayer_weighted_cross hq _) n,ih]
    change natCast n + omegaHaarWeightedPair (omegaBinaryHaarSeriesLayer (fun _ => 𝟙) n)
      (omegaBinaryHaarSeriesLayer (fun _ => 𝟙) n) = natCast (UnitChild.only :: n)
    rw [omegaBinaryHaarSeriesLayer_norm,one_mul,natCast_cons,add_comm]

theorem omegaBinaryHaarSeriesOperator_norm (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) (H : TreeN) :
    (omegaHaarWeightedForm _ hq).sq (omegaHaarSpectralPot (omegaBinaryHaarSeriesPot (fun n => eps n) H)) = natCast H :=
  ((omegaHaarWeightedForm _ hq).sq_congr (omegaBinaryHaarSeriesPot_spectral_eps H)).trans (omegaBinaryHaarSeriesUnit_norm hq H)

def omegaBinaryHaarFormWitness (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) : OmegaHaarCompletion (TreeN.succ TreeN.one) hq :=
  omegaHaarFormEmbed hq hp (cls (omegaBinaryFormSeriesMC hq hp))

theorem omegaBinaryHaarFormWitness_domain (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) :
    OmegaHaarTrackedFormDomain hq hp (omegaBinaryHaarFormWitness hq hp) :=
  ⟨omegaBinaryFormSeriesMC hq hp,rfl,fun n => omegaBinaryHaarSeriesPot_balanced (fun j => eps j) n⟩

theorem omegaBinaryHaarFormWitness_cut (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) (H : TreeN) :
    omegaHaarDepthCut hq H (omegaBinaryHaarFormWitness hq hp) =
      Energy.embed (omegaHaarWeightedForm _ hq) (omegaBinaryHaarSeriesPot (fun n => eps n) H) := by
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨H,fun n hn => ?_⟩
  let Q := omegaHaarWeightedForm (TreeN.succ TreeN.one) hq
  let p := omegaBinaryHaarSeriesPot (fun n => eps n) H
  change Q.sq ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H)
    (omegaBinaryHaarSeriesPot (fun j => eps j) n)).sub p) ≤ eps k * eps k
  have he : FinPot.Eqv ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H)
      (omegaBinaryHaarSeriesPot (fun j => eps j) n)).sub p) (p.sub p) := by
    intro w
    exact congrArg (fun t : QStar => t + -p.fn w) (omegaBinaryHaarSeriesPot_cut (fun j => eps j) H n hn w)
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact epsq_nonneg k

theorem omegaBinaryHaarFormWitness_not_operator (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) :
    ¬ ∃ y, OmegaHaarTrackedOperatorGraph hq (omegaBinaryHaarFormWitness hq hp) y := by
  apply omegaHaarUnboundedCut_excludes_graph
  intro M
  obtain ⟨H,hH⟩ := TreeR.archimedean (TreeR.ofQ M)
  refine ⟨H,omegaBinaryHaarSeriesPot (fun n => eps n) H,omegaBinaryHaarSeriesPot_balanced _ _,
    omegaBinaryHaarFormWitness_cut hq hp H,?_⟩
  rw [omegaBinaryHaarSeriesOperator_norm hq H]
  exact TreeR.lt_of_ofQ_lt hH

theorem omegaBinaryHaarOperatorDomain_strict (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) :
    ∃ x, OmegaHaarTrackedFormDomain hq hp x ∧ ¬ ∃ y, OmegaHaarTrackedOperatorGraph hq x y :=
  ⟨omegaBinaryHaarFormWitness hq hp,omegaBinaryHaarFormWitness_domain hq hp,omegaBinaryHaarFormWitness_not_operator hq hp⟩

end Rootless
end LocalStar
