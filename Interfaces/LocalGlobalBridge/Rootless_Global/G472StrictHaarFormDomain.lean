import Rootless_Global.G471HaarFormDepthProjection
import Rootless_Global.G465StrictHaarOperatorDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaBinarySlowAmplitude : TreeN → QStar
  | [] => 𝟙
  | _::[] => 𝟙
  | _::_::n => eps TreeN.one * omegaBinarySlowAmplitude n

theorem omegaBinarySlowAmplitude_scale (n : TreeN) :
    (eps (K := QStar) TreeN.one * eps TreeN.one) * eps n = eps (TreeN.succ (TreeN.succ n)) := by
  have h (m : TreeN) : eps (K := QStar) TreeN.one * eps m = eps (TreeN.succ m) := (eps_add TreeN.one m).symm
  rw [mul_assoc (eps (K := QStar) TreeN.one) (eps TreeN.one) (eps n),h n,h (TreeN.succ n)]

theorem omegaBinarySlowAmplitude_sq_bounds : ∀ n : TreeN,
    eps n ≤ omegaBinarySlowAmplitude n * omegaBinarySlowAmplitude n ∧
      omegaBinarySlowAmplitude n * omegaBinarySlowAmplitude n ≤ eps n + eps n
  | [] => by
    change eps TreeN.zero ≤ (𝟙 : QStar) * 𝟙 ∧ (𝟙 : QStar) * 𝟙 ≤ eps TreeN.zero + eps TreeN.zero
    rw [one_mul,eps_zero]
    exact ⟨TOField.le_refl _,le_add_of_nonneg_right (zero_le_one (K := QStar))⟩
  | UnitChild.only::[] => by
    change eps TreeN.one ≤ (𝟙 : QStar) * 𝟙 ∧ (𝟙 : QStar) * 𝟙 ≤ eps TreeN.one + eps TreeN.one
    rw [one_mul]
    change eps TreeN.one ≤ (𝟙 : QStar) ∧ (𝟙 : QStar) ≤ eps (TreeN.succ TreeN.zero) + eps (TreeN.succ TreeN.zero)
    rw [eps_succ_add TreeN.zero,eps_zero]
    exact ⟨eps_le_one _,TOField.le_refl _⟩
  | UnitChild.only::UnitChild.only::n => by
    change eps (TreeN.succ (TreeN.succ n)) ≤
      (eps TreeN.one * omegaBinarySlowAmplitude n) * (eps TreeN.one * omegaBinarySlowAmplitude n) ∧
      (eps TreeN.one * omegaBinarySlowAmplitude n) * (eps TreeN.one * omegaBinarySlowAmplitude n) ≤
        eps (TreeN.succ (TreeN.succ n)) + eps (TreeN.succ (TreeN.succ n))
    let c : QStar := eps TreeN.one * eps TreeN.one
    have hc : 𝟘 ≤ c := mul_self_nonneg _
    have he : c * eps n = eps (TreeN.succ (TreeN.succ n)) := omegaBinarySlowAmplitude_scale n
    have hsq : (eps TreeN.one * omegaBinarySlowAmplitude n) * (eps TreeN.one * omegaBinarySlowAmplitude n) =
        c * (omegaBinarySlowAmplitude n * omegaBinarySlowAmplitude n) := mul_mul_mul_comm _ _ _ _
    rw [hsq]
    constructor
    · exact le_trans (le_of_eq he.symm) (mul_le_mul_of_nonneg_left hc (omegaBinarySlowAmplitude_sq_bounds n).1)
    · refine le_trans (mul_le_mul_of_nonneg_left hc (omegaBinarySlowAmplitude_sq_bounds n).2) ?_
      apply le_of_eq
      rw [left_distrib c (eps n) (eps n),he]

theorem omegaBinarySlowLayer_boundary_upper (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) (n : TreeN) :
    (omegaHaarWeightedForm _ hq).sq (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n) ≤ eps n + eps n := by
  change omegaHaarWeightedPair (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n)
    (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n) ≤ eps n + eps n
  rw [omegaBinaryHaarSeriesLayer_norm]
  exact (omegaBinarySlowAmplitude_sq_bounds n).2

theorem omegaBinarySlowLayer_form_lower (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) (n : TreeN) :
    𝟙 ≤ (omegaHaarFormNorm _ hq hp).sq (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n) := by
  rw [omegaBinaryHaarSeriesLayer_form hq hp,omegaBinaryHaarRate_exact]
  let a := omegaBinarySlowAmplitude n
  have h := mul_le_mul_of_nonneg_left (le_of_lt (natCast_twoPow_pos (K := QStar) n))
    (omegaBinarySlowAmplitude_sq_bounds n).1
  rw [natCast_twoPow_mul_eps] at h
  have hh := add_le_add (mul_self_nonneg a) h
  rw [zero_add] at hh
  exact hh

def omegaBinarySlowBoundaryMC (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) : MC (omegaHaarWeightedForm _ hq) := by
  let C : QStar := (𝟙 + 𝟙) + (𝟙 + 𝟙)
  have h2 : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := by
    have he := add_le_add (zero_le_one (K := QStar)) (zero_le_one (K := QStar))
    rw [add_zero] at he
    exact he
  have hC : 𝟘 ≤ C := by
    have he := add_le_add h2 h2
    rw [add_zero] at he
    exact he
  apply omegaBinarySeriesMC (omegaHaarWeightedForm _ hq) omegaBinarySlowAmplitude
    (omegaBinarySeriesLayer_weighted_cross hq _) C hC
  intro n
  refine le_trans (omegaBinarySlowLayer_boundary_upper hq n) ?_
  apply le_of_eq
  change eps n + eps n = ((𝟙 + 𝟙) + (𝟙 + 𝟙)) * eps (TreeN.succ n)
  have he : (𝟙 + 𝟙 : QStar) * eps (TreeN.succ n) = eps n := by
    rw [right_distrib (𝟙 : QStar) 𝟙 (eps (TreeN.succ n)),one_mul,eps_succ_add]
  rw [right_distrib (𝟙+𝟙) (𝟙+𝟙) (eps (TreeN.succ n)),he]

def omegaBinarySlowBoundaryWitness (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) :
    OmegaHaarCompletion (TreeN.succ TreeN.one) hq := cls (omegaBinarySlowBoundaryMC hq)

theorem omegaBinarySlowBoundaryWitness_balanced (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) :
    OmegaHaarTrackedBoundary (TreeN.succ TreeN.one) hq (omegaBinarySlowBoundaryWitness hq) :=
  (omegaHaarTrackedBoundary_iff_balanced _ hq _).mpr
    ⟨omegaBinarySlowBoundaryMC hq,rfl,fun n => omegaBinaryHaarSeriesPot_balanced omegaBinarySlowAmplitude n⟩

theorem omegaBinarySlowBoundaryWitness_cut (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) (H : TreeN) :
    omegaHaarDepthCut hq H (omegaBinarySlowBoundaryWitness hq) =
      Energy.embed (omegaHaarWeightedForm _ hq) (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H) := by
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨H,fun n hn => ?_⟩
  let Q := omegaHaarWeightedForm (TreeN.succ TreeN.one) hq
  let p := omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H
  change Q.sq ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H)
    (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude n)).sub p) ≤ eps k * eps k
  have he : FinPot.Eqv ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H)
      (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude n)).sub p) (p.sub p) := by
    intro w
    exact congrArg (fun t : QStar => t + -p.fn w) (omegaBinaryHaarSeriesPot_cut omegaBinarySlowAmplitude H n hn w)
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact epsq_nonneg k

theorem omegaBinarySlowSeries_form_lower (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) (H : TreeN) :
    natCast H ≤ (omegaHaarFormNorm _ hq hp).sq (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H) := by
  let Q := omegaHaarFormNorm (TreeN.succ TreeN.one) hq hp
  induction H with
  | nil => exact Q.sq_nonneg _
  | cons c n ih =>
    cases c
    change natCast (UnitChild.only :: n) ≤ Q.sq (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude (TreeN.succ n))
    rw [omegaBinarySeries_sq_step Q _ (omegaBinarySeriesLayer_form_cross hq hp _) n,natCast_cons,add_comm (𝟙 : QStar) (natCast n)]
    exact add_le_add ih (omegaBinarySlowLayer_form_lower hq hp n)

theorem omegaBinarySlowBoundaryWitness_not_form (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) :
    ¬ OmegaHaarTrackedFormDomain hq hp (omegaBinarySlowBoundaryWitness hq) := by
  apply omegaHaarUnboundedFormCut_excludes_domain hq hp
  intro M
  obtain ⟨H,hH⟩ := TreeR.archimedean (TreeR.ofQ M)
  refine ⟨H,omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H,omegaBinarySlowBoundaryWitness_cut hq H,?_⟩
  exact lt_of_lt_of_le (TreeR.lt_of_ofQ_lt hH) (omegaBinarySlowSeries_form_lower hq hp H)

theorem omegaBinaryHaarFormDomain_strict (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) :
    ∃ x, OmegaHaarTrackedBoundary (TreeN.succ TreeN.one) hq x ∧ ¬ OmegaHaarTrackedFormDomain hq hp x :=
  ⟨omegaBinarySlowBoundaryWitness hq,omegaBinarySlowBoundaryWitness_balanced hq,omegaBinarySlowBoundaryWitness_not_form hq hp⟩

end Rootless
end LocalStar
