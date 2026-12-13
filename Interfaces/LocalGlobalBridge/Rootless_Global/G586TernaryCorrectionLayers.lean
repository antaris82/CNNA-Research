import Rootless_Global.G575HaarBinarySpectralTarget
import Rootless_Global.G445HaarFamilySpectralExtension

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaBinaryIntoTernary : Word (Child (TreeN.succ TreeN.one)) →
    Word (Child (TreeN.succ (TreeN.succ TreeN.one)))
  | [] => []
  | c::w => Child.incl UnitChild.only c :: omegaBinaryIntoTernary w

theorem omegaBinaryIntoTernary_injective (u v : Word (Child (TreeN.succ TreeN.one)))
    (h : omegaBinaryIntoTernary u = omegaBinaryIntoTernary v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons c w => cases h
  | cons c u ih =>
    cases v with
    | nil => cases h
    | cons d v =>
      have hh := List.cons.inj h
      have hc := Child.incl_injective hh.1
      rw [hc,ih v hh.2]

def omegaTernaryCorrectionAmplitude (t : QStar) : TreeN → QStar :=
  fun c => if c = TreeN.succ TreeN.one then -(t+t) else t

theorem omegaTernaryCorrectionAmplitude_balanced (t : QStar) :
    FinSum.sumC (TreeN.succ (TreeN.succ TreeN.one))
      (fun c => omegaTernaryCorrectionAmplitude t c.idx) = 𝟘 := by
  change (𝟘 : QStar)+t+t+-(t+t)=𝟘
  rw [zero_add,add_neg_cancel]

theorem omegaTernaryCorrectionAmplitude_energy (t : QStar) :
    omegaBalancedAmplitudeNorm (TreeN.succ TreeN.one) (omegaTernaryCorrectionAmplitude t) *
      (𝟙 + -inv (omegaNoteArity (TreeN.succ TreeN.one))) = (𝟙+𝟙)*((𝟙+𝟙)*(t*t)) := by
  let q : QStar := (𝟙+𝟙)+𝟙
  have hq : q ≠ 𝟘 := ne_zero_of_pos (natCast_pos (K := QStar)
    (TreeN.zero_lt_succ (TreeN.succ TreeN.one)))
  have hc : q*(𝟙 + -inv q) = 𝟙+𝟙 := by
    rw [left_distrib,mul_one,mul_neg,mul_inv_self hq]
    dsimp only [q]
    rw [add_assoc,add_neg_cancel,add_zero]
  have hn : omegaBalancedAmplitudeNorm (TreeN.succ TreeN.one) (omegaTernaryCorrectionAmplitude t) =
      q*((𝟙+𝟙)*(t*t)) := by
    change ((𝟘 : QStar)+t*t+t*t+(-(t+t))*(-(t+t))) = q*((𝟙+𝟙)*(t*t))
    rw [zero_add,neg_mul_neg,add_mul_self]
    dsimp only [q]
    simp only [right_distrib,one_mul,add_assoc]
  rw [hn]
  change (q*((𝟙+𝟙)*(t*t)))*(𝟙 + -inv q) = _
  rw [mul_right_comm,hc]

def omegaTernaryCorrectionLayer (o : OmegaNode TreeN.zero) (n : TreeN) (t : QStar) :
    OmegaNode TreeN.zero → QStar := fun x =>
  sumL (omegaSectorWords (TreeN.succ TreeN.one) n) (fun w =>
    omegaShiftedHaarMode (TreeN.succ TreeN.one)
      (omegaSelectedWordNode TreeN.zero o (omegaBinaryIntoTernary w)) (omegaTernaryCorrectionAmplitude t) x)

theorem omegaTernaryCorrectionLayer_exactEnergy (o : OmegaNode TreeN.zero) (n : TreeN) (t : QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaTernaryCorrectionLayer o n t)
      (omegaWordLevelCount (TreeN.succ TreeN.one) n * ((𝟙+𝟙)*((𝟙+𝟙)*(t*t)))) := by
  have hn : NodupL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n)) :=
    sectorNodupMap _ _ omegaBinaryIntoTernary_injective (omegaSectorWords_nodup _ _)
  have h := omegaHaarFamily_distinct_energy_exact TreeN.one o omegaBinaryIntoTernary
    (fun _ => omegaTernaryCorrectionAmplitude t) TreeZ.zeroZ TreeN.one (TreeN.succ_ne_zero TreeN.zero)
    (omegaSectorWords (TreeN.succ TreeN.one) n) hn (fun _ _ => omegaTernaryCorrectionAmplitude_balanced t)
  have he : sumL (omegaSectorWords (TreeN.succ TreeN.one) n)
      (fun _ => omegaBalancedAmplitudeNorm (TreeN.succ TreeN.one) (omegaTernaryCorrectionAmplitude t) *
        (𝟙 + -inv (omegaNoteArity (TreeN.succ TreeN.one)))) =
      omegaWordLevelCount (TreeN.succ TreeN.one) n * ((𝟙+𝟙)*((𝟙+𝟙)*(t*t))) := by
    rw [omegaSectorWords_sum,omegaWordLevelSum_const,omegaTernaryCorrectionAmplitude_energy]
  rw [he] at h
  exact h

theorem omegaTernaryCorrectionLayer_dyadicEnergy (o : OmegaNode TreeN.zero) (n : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (omegaTernaryCorrectionLayer o n (eps (TreeN.succ (TreeN.succ (TreeN.succ n)))))
      (eps (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n))))) := by
  have h := omegaTernaryCorrectionLayer_exactEnergy o n
    (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n))))
  have hs : (𝟙+𝟙)*((𝟙+𝟙)*(eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n))) *
      eps (TreeN.succ (TreeN.succ (TreeN.succ n))))) =
      eps (TreeN.succ (TreeN.succ n))*eps (TreeN.succ (TreeN.succ n)) := by
    rw [← eps_succ_add (TreeN.succ (TreeN.succ n))]
    simp only [left_distrib,right_distrib,one_mul,add_assoc]
  rw [hs,omegaBinaryCylinderLevelCount] at h
  have he : natCast (K := QStar) (twoPow n) *
      (eps (TreeN.succ (TreeN.succ n))*eps (TreeN.succ (TreeN.succ n))) =
      eps (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n)))) := by
    change natCast (K := QStar) (twoPow n) *
      (eps ((TreeN.succ TreeN.one)+n)*eps ((TreeN.succ TreeN.one)+n)) =
      eps (((TreeN.succ TreeN.one)+(TreeN.succ TreeN.one))+n)
    rw [eps_add,eps_add]
    calc
      _ = (eps (K := QStar) (TreeN.succ TreeN.one)*eps (TreeN.succ TreeN.one))*
          ((natCast (twoPow n)*eps n)*eps n) := by
        simp only [mul_assoc,mul_comm,mul_left_comm]
      _ = _ := by rw [natCast_twoPow_mul_eps,one_mul,← eps_add]
  rw [he] at h
  exact h

def omegaTernaryCorrectionPrefixBudget : TreeN → QStar
  | [] => 𝟘
  | _::n => eps (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n)))) +
      omegaTernaryCorrectionPrefixBudget n

theorem omegaTernaryCorrectionPrefixBudget_exact (n : TreeN) :
    omegaTernaryCorrectionPrefixBudget n + eps (TreeN.succ (TreeN.succ (TreeN.succ n))) =
      eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) := by
  induction n with
  | nil => exact zero_add _
  | cons c n ih =>
    cases c
    change eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n)))) +
      omegaTernaryCorrectionPrefixBudget n +
        eps (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n)))) = _
    rw [add_comm (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n))))),
      add_assoc,eps_succ_add]
    exact ih

theorem omegaTernaryCorrectionPrefixBudget_remainder (n : TreeN) :
    eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) + -omegaTernaryCorrectionPrefixBudget n =
      eps (TreeN.succ (TreeN.succ TreeN.one))*eps n := by
  have h := congrArg (fun x : QStar => x + -omegaTernaryCorrectionPrefixBudget n)
    (omegaTernaryCorrectionPrefixBudget_exact n)
  rw [add_right_comm,add_neg_cancel,zero_add] at h
  exact h.symm.trans (eps_add (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) n)

end Rootless
end LocalStar
