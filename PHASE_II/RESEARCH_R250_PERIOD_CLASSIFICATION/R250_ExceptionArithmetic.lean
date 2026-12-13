import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

local instance r250QDecEq : DecidableEq QStar := fun x y => decEqK x y

abbrev r250FourN : TreeN := TreeN.succ r247Three
abbrev r250ThreeQ : QStar := (𝟙+𝟙)+𝟙

theorem r250_nonbinary_no_quarter (b d k : TreeN) (h : TreeN.PathLE (TreeN.succ b) d) :
    r249Lambda (TreeN.succ b) d k ≠ r242QuarterQ := by
  have h4 : r250FourQ ≤ r249P (TreeN.succ b)+𝟙 := by
    have he : (natCast (K := QStar) r250FourN) ≤ natCast (TreeN.succ (r248Arity (TreeN.succ b))) :=
      TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le b)))))
    have hcast : natCast (K := QStar) r250FourN = r250FourQ := by decide +kernel
    have hsum : r249P (TreeN.succ b)+𝟙 = natCast (K := QStar) (TreeN.succ (r248Arity (TreeN.succ b))) := by
      change r249P (TreeN.succ b)+𝟙 = 𝟙+r249P (TreeN.succ b)
      exact add_comm _ _
    rw [hsum,← hcast]
    exact he
  intro hl
  have hh := TOField.lt_of_le_of_lt (TOField.mul_le_mul_of_nonneg_right
    (eps_nonneg (K := QStar) (TreeN.succ TreeN.one)) h4)
    (show (r249P (TreeN.succ b)+𝟙)*r242QuarterQ < 𝟙 from by
      rw [← hl]; exact r250_lambda_scaled_lt (TreeN.succ b) d k h)
  rw [r250_four_quarter] at hh
  exact TOField.lt_irrefl _ hh

private theorem r250_cert_binary_diff : polyCheck
  ((PE.one+(PE.one+PE.var TreeN.zero))+ -(PE.one+PE.one)) (PE.var TreeN.zero) = true := by decide +kernel

private theorem r250_binary_diff (d : TreeN) : r249P d + -r249P TreeN.zero = natCast (K := QStar) d := by
  have h2 : r249P TreeN.zero = (𝟙+𝟙 : QStar) := by decide +kernel
  rw [h2]
  exact polyCheck_sound (ρ := lookup [natCast (K := QStar) d]) r250_cert_binary_diff

theorem r250_binary_closed (d k : TreeN) :
    (r250ThreeQ*(𝟙+natCast (K := QStar) d))*r249Lambda TreeN.zero d k =
      natCast d*(𝟙 + -(eps (K := QStar) k*eps k)) := by
  have hh := r249C_lambda_closed TreeN.zero d k
  change ((r249P TreeN.zero+𝟙)*(r249P d + -𝟙))*r249Lambda TreeN.zero d k = (r249P d + -r249P TreeN.zero)*(𝟙 + -(omegaNoteDecay TreeN.one k*omegaNoteDecay TreeN.one k)) at hh
  rw [r250_arity_minus_one,r250_binary_diff] at hh
  have h3 : r249P TreeN.zero+𝟙 = r250ThreeQ := by decide +kernel
  rw [h3,r96D_decay1] at hh
  exact hh

private theorem r250_cert_binary_relation : polyCheck
    (PE.var TreeN.zero + -((PE.one+PE.one)+PE.one))
    (((((PE.one+PE.one)*(PE.one+PE.one))*PE.var TreeN.zero)*(PE.var TreeN.one*PE.var TreeN.one))+
      ((((PE.one+PE.one)*(PE.one+PE.one))*(PE.var TreeN.zero*(PE.one+ -(PE.var TreeN.one*PE.var TreeN.one))))+
      -(((PE.one+PE.one)+PE.one)*(PE.one+PE.var TreeN.zero)))) = true := by decide +kernel

theorem r250_binary_relation (d k : TreeN) (hl : r249Lambda TreeN.zero d k = r242QuarterQ) :
    natCast (K := QStar) d + -r250ThreeQ = (r250FourQ*natCast d)*(eps (K := QStar) k*eps k) := by
  let t : QStar := natCast d
  let z : QStar := eps k
  have hc := r250_binary_closed d k
  rw [hl] at hc
  have he : r250FourQ*((r250ThreeQ*(𝟙+t))*r242QuarterQ) = r250ThreeQ*(𝟙+t) := by
    rw [mul_comm (r250ThreeQ*(𝟙+t)) r242QuarterQ,← mul_assoc,r250_four_quarter,one_mul]
  have h4 : r250ThreeQ*(𝟙+t) = r250FourQ*(t*(𝟙 + -(z*z))) :=
    he.symm.trans (congrArg (fun a : QStar => r250FourQ*a) hc)
  have hp : t + -r250ThreeQ = (r250FourQ*t)*(z*z) +
      (r250FourQ*(t*(𝟙 + -(z*z))) + -(r250ThreeQ*(𝟙+t))) :=
    polyCheck_sound (ρ := lookup [t,z]) r250_cert_binary_relation
  rw [← h4,add_neg_cancel,add_zero] at hp
  exact hp

private theorem r250_cert_four_minus_three : polyCheck
    ((((PE.one+PE.one)*(PE.one+PE.one))+PE.var TreeN.zero)+ -((PE.one+PE.one)+PE.one))
    (PE.one+PE.var TreeN.zero) = true := by decide +kernel

theorem r250_binary_d_ge_four (d k : TreeN) (hd : TreeN.PathLT TreeN.zero d)
    (hl : r249Lambda TreeN.zero d k = r242QuarterQ) : TreeN.PathLE r250FourN d := by
  have hrel := r250_binary_relation d k hl
  have h4 : (𝟘 : QStar) < r250FourQ := by decide +kernel
  have hpos := TOField.mul_pos (TOField.mul_pos h4 (TOField.natCast_pos hd)) (TOField.mul_pos (eps_pos k) (eps_pos k))
  rw [← hrel] at hpos
  have hc3 : natCast (K := QStar) r247Three = r250ThreeQ := by decide +kernel
  rcases TreeN.le_or_lt d r247Three with hle | hlt
  · have hq := TOField.natCast_le (K := QStar) hle
    rw [hc3] at hq
    have hh := TOField.add_le_add_right (-r250ThreeQ) hq
    rw [add_neg_cancel] at hh
    exact False.elim (hpos hh)
  · exact TreeN.succ_le_of_lt hlt

theorem r250_binary_not_depth_one (d : TreeN) : r249Lambda TreeN.zero d TreeN.one ≠ r242QuarterQ := by
  intro hl
  have hh := r250_binary_relation d TreeN.one hl
  change natCast (K := QStar) d + -r250ThreeQ = (r250FourQ*natCast d)*(r242HalfQ*r242HalfQ) at hh
  rw [r242_half_sq,mul_right_comm,r250_four_quarter,one_mul] at hh
  have he : -r250ThreeQ = 𝟘 := add_left_cancel (hh.trans (add_zero _).symm)
  exact (show -r250ThreeQ ≠ (𝟘 : QStar) from by decide +kernel) he

theorem r250_binary_d_offset (d : TreeN) (hd : TreeN.PathLE r250FourN d) :
    ∃ r : TreeN, d = r250FourN+r ∧ natCast (K := QStar) d + -r250ThreeQ = 𝟙+natCast r ∧
      natCast (K := QStar) d*r242QuarterQ = 𝟙+natCast r*r242QuarterQ := by
  obtain ⟨r,hr⟩ := TreeN.exists_of_le hd
  have hcast : natCast (K := QStar) r250FourN = r250FourQ := by decide +kernel
  have hq : natCast (K := QStar) d = r250FourQ+natCast r := by rw [hr,TOField.natCast_add,hcast]
  refine ⟨r,hr,?_,?_⟩
  · rw [hq]
    exact polyCheck_sound (ρ := lookup [natCast (K := QStar) r]) r250_cert_four_minus_three
  · rw [hq,right_distrib,r250_four_quarter]

theorem r250_binary_not_deep (d k : TreeN) (hd : TreeN.PathLT TreeN.zero d) (hk : TreeN.PathLE r247Three k) :
    r249Lambda TreeN.zero d k ≠ r242QuarterQ := by
  intro hl
  have hrel := r250_binary_relation d k hl
  obtain ⟨r,hr,hleft,hright⟩ := r250_binary_d_offset d (r250_binary_d_ge_four d k hd hl)
  have hu : natCast (K := QStar) r*r242QuarterQ ≤ natCast r := by
    have hh := TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg (K := QStar) r) (eps_le_one (K := QStar) (TreeN.succ TreeN.one))
    rw [mul_one] at hh
    exact hh
  have hle : natCast (K := QStar) d*r242QuarterQ ≤ natCast d + -r250ThreeQ := by
    rw [hleft,hright]
    exact TOField.add_le_add_left 𝟙 hu
  let z : QStar := eps k
  let u : QStar := eps r247Three
  have hz : z ≤ u := eps_le_eps hk
  have hh := TOField.mul_le_mul (eps_nonneg (K := QStar) k) hz (eps_nonneg (K := QStar) k) hz
  have hm := TOField.mul_le_mul_of_nonneg_left (show (𝟘 : QStar) ≤ r250FourQ from by decide +kernel) hh
  have hsmall : r250FourQ*(eps (K := QStar) r247Three*eps r247Three) < r242QuarterQ := by decide +kernel
  have hs : r250FourQ*(z*z) < r242QuarterQ := TOField.lt_of_le_of_lt hm hsmall
  have ht : (𝟘 : QStar) < natCast d := TOField.natCast_pos hd
  have hp : natCast (K := QStar) d*(r250FourQ*(z*z)) < natCast d*r242QuarterQ :=
    TOField.lt_of_le_of_ne (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ht) (TOField.le_of_lt hs))
      (fun he => TOField.ne_of_lt hs (mul_left_cancel' (LocalStar.ne_zero_of_pos ht) he))
  rw [← mul_assoc,mul_comm (natCast (K := QStar) d) r250FourQ,← hrel] at hp
  exact hp hle

theorem r250_binary_depth_two_d (d : TreeN) (hd : TreeN.PathLT TreeN.zero d)
    (hl : r249Lambda TreeN.zero d (TreeN.succ TreeN.one) = r242QuarterQ) : d = r250FourN := by
  have hrel := r250_binary_relation d (TreeN.succ TreeN.one) hl
  change natCast (K := QStar) d + -r250ThreeQ = (r250FourQ*natCast d)*(r242QuarterQ*r242QuarterQ) at hrel
  rw [mul_comm r250FourQ (natCast (K := QStar) d),mul_assoc,← mul_assoc r250FourQ,r250_four_quarter,one_mul] at hrel
  obtain ⟨r,hr,hleft,hright⟩ := r250_binary_d_offset d (r250_binary_d_ge_four d (TreeN.succ TreeN.one) hd hl)
  rw [hleft,hright] at hrel
  have he := add_left_cancel hrel
  cases r with
  | nil => exact hr.trans (TreeN.add_zero _)
  | cons c r =>
    cases c
    have hp : (𝟘 : QStar) < natCast (TreeN.succ r) := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hh : (𝟙 : QStar) = r242QuarterQ := mul_left_cancel' (LocalStar.ne_zero_of_pos hp) ((mul_one _).trans he)
    exact False.elim ((show (𝟙 : QStar) ≠ r242QuarterQ from by decide +kernel) hh)

theorem r250_quarter_parameters (b d k : TreeN) (hlt : TreeN.PathLT b d) (hk : TreeN.PathLT TreeN.zero k)
    (hl : r249Lambda b d k = r242QuarterQ) : b = TreeN.zero ∧ d = r250FourN ∧ k = TreeN.succ TreeN.one := by
  cases b with
  | cons c b =>
    cases c
    exact False.elim (r250_nonbinary_no_quarter b d k (TreeN.le_of_lt hlt) hl)
  | nil =>
    cases k with
    | nil => exact False.elim (TreeN.lt_irrefl _ hk)
    | cons c k =>
      cases c
      cases k with
      | nil => exact False.elim (r250_binary_not_depth_one d hl)
      | cons c k =>
        cases c
        cases k with
        | nil => exact ⟨rfl,r250_binary_depth_two_d d hlt hl,rfl⟩
        | cons c k =>
          cases c
          exact False.elim (r250_binary_not_deep d _ hlt (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le k)))) hl)

theorem r250_quarter_exception_value : r249Lambda TreeN.zero r250FourN (TreeN.succ TreeN.one) = r242QuarterQ := by
  have hh := r250_binary_closed r250FourN (TreeN.succ TreeN.one)
  have hcast : natCast (K := QStar) r250FourN = r250FourQ := by decide +kernel
  rw [hcast] at hh
  have hc : (r250ThreeQ*(𝟙+r250FourQ))*r242QuarterQ = r250FourQ*(𝟙 + -(r242QuarterQ*r242QuarterQ)) := by
    have hl : r250ThreeQ*(𝟙+r250FourQ) = r250FourQ*r250FourQ + -𝟙 := by decide +kernel
    calc
      _ = (r250FourQ*r250FourQ + -𝟙)*r242QuarterQ := congrArg (fun a : QStar => a*r242QuarterQ) hl
      _ = r250FourQ + -r242QuarterQ := by rw [right_distrib, mul_assoc,r250_four_quarter,mul_one,neg_mul,one_mul]
      _ = _ := by rw [left_distrib,mul_one,mul_neg,← mul_assoc,r250_four_quarter,one_mul]
  have hn : r250ThreeQ*(𝟙+r250FourQ) ≠ (𝟘 : QStar) := by decide +kernel
  exact mul_left_cancel' hn (hh.trans hc.symm)

theorem r250_quarter_iff_parameters (b d k : TreeN) (hlt : TreeN.PathLT b d) (hk : TreeN.PathLT TreeN.zero k) :
    r249Lambda b d k = r242QuarterQ ↔ b = TreeN.zero ∧ d = r250FourN ∧ k = TreeN.succ TreeN.one := by
  constructor
  · exact r250_quarter_parameters b d k hlt hk
  · rintro ⟨hb,hd,hk'⟩
    rw [hb,hd,hk']
    exact r250_quarter_exception_value

end LocalStar.Rootless
