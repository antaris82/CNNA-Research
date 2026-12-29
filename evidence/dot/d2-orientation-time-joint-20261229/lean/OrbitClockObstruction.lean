import AngleRadianNorm
import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling
open CNNA.D2RadianSymmetry CNNA.PaperEWaiting.RealAngle CNNA.PaperEWaiting.RealAngleModulus
namespace CNNA.OrbitClockObstruction

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "one" => (s o)
local notation "two" => (s (s o))

def phaseRead (n : TreeN) : C := phasePoint (phaseOrbit n)

theorem orbit_one_coeff : phaseOrbit one=(phaseC,quarterQ) := by
    change phaseStep (𝟙,𝟘)=(phaseC,quarterQ)
    unfold phaseStep
    rw [mul_one,mul_zero,neg_zero,add_zero,mul_one,mul_zero,add_zero]

theorem orbit_two_coeff : phaseOrbit two=phaseStep (phaseC,quarterQ) := by
    change phaseStep (phaseOrbit one)=_
    rw [orbit_one_coeff]

theorem real_increases : (phaseRead one).1<(phaseRead two).1 := by
    change ofQ (phaseOrbit one).1<ofQ (phaseOrbit two).1
    rw [orbit_one_coeff,orbit_two_coeff]
    change ofQ phaseC < ofQ (phaseC*phaseC + -(quarterQ*r162SevenQ*quarterQ))
    let a : F := ofQ phaseC
    let b : F := ofQ quarterQ
    let r : F := ofQ r162SevenQ
    have hQ : halfQ < threeQuarterQ := by
      unfold threeQuarterQ
      have hh := TOField.add_lt_add_right halfQ quarter_pos
      rwa [zero_add] at hh
    have haQ : phaseC < -halfQ := by
      unfold phaseC
      exact TOField.neg_lt_neg hQ
    have ha : a < -ofQ halfQ := by
      rw [← ofQ_neg]
      exact ofQ_lt_ofQ haQ
    have hsum : a+a < -ofQ halfQ + -ofQ halfQ := by
      have hh := TreeR.add_lt_add_right a ha
      have hh' := TreeR.add_lt_add_right (-ofQ halfQ) ha
      rw [add_comm a (-ofQ halfQ)] at hh'
      exact TreeR.lt_trans hh hh' 
    rw [← neg_add,← ofQ_add halfQ halfQ,half_double,ofQ_one] at hsum
    have hpos := TreeR.add_lt_add_right (-(a+a)) hsum
    rw [add_neg_cancel,add_comm (-𝟙)] at hpos
    have hnegQ : phaseC < 𝟘 := by
      unfold phaseC
      have h := TOField.neg_lt_neg threeQuarter_pos
      rwa [neg_zero] at h
    have hneg : a<𝟘 := by rw [← ofQ_zero]; exact ofQ_lt_ofQ hnegQ
    have ha' := TreeR.add_lt_add_right (-a) hneg
    rw [add_neg_cancel,zero_add] at ha'
    have hgap := TreeR.add_lt_add_right 𝟙 ha'
    rw [zero_add,add_comm (-a)] at hgap
    have hgap0 := TreeR.lt_trans TreeR.zero_lt_one hgap
    have hn0 := congrArg (fun q : QStar => (ofQ q:F)) phase_coeff_norm
    rw [ofQ_add,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_one] at hn0
    have hn : a*a+b*r*b=𝟙 := by
      change a*a+b*b*r=𝟙 at hn0
      rw [mul_right_comm] at hn0
      exact hn0
    have he : a*a + -(b*r*b) + -a = (𝟙 + -a)*(-(a+a) + -𝟙) + -(a*a+b*r*b + -𝟙) := by
      let X := PE.var o
      let Y := PE.var (s o)
      let Z := PE.var (s (s o))
      exact polyCheck_sound (lookup [a,b,r]) (show polyCheck
        (X*X + -(Y*Z*Y) + -X)
        ((PE.one + -X)*(-(X+X) + -PE.one) + -(X*X+Y*Z*Y + -PE.one))=true from by decide +kernel)
    rw [hn,add_neg_cancel,neg_zero,add_zero] at he
    have hp : 𝟘 < a*a + -(b*r*b) + -a := by rw [he]; exact TreeR.mul_pos hgap0 hpos
    have hpp := TreeR.add_lt_add_right a hp
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hpp
    rw [ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul]
    exact hpp

theorem first_ordinate_pos : 𝟘<(phaseRead one).2 := by
    change 𝟘<ofQ (phaseOrbit one).2*r162SqrtSevenReal
    have h : 𝟘<ofQ (phaseOrbit one).2 := by
      rw [← ofQ_zero]
      rw [orbit_one_coeff]
      exact ofQ_lt_ofQ quarter_pos
    exact TreeR.mul_pos h r162SqrtSevenReal_pos

theorem second_ordinate_neg : (phaseRead two).2<𝟘 := by
    change ofQ (phaseOrbit two).2*r162SqrtSevenReal<𝟘
    have h : ofQ (phaseOrbit two).2<𝟘 := by
      rw [← ofQ_zero]
      rw [orbit_two_coeff]
      change ofQ (quarterQ*phaseC+phaseC*quarterQ)<ofQ 𝟘
      rw [ofQ_add,ofQ_mul,ofQ_mul,ofQ_zero]
      have hq : 𝟘<ofQ quarterQ := by rw [← ofQ_zero]; exact ofQ_lt_ofQ quarter_pos
      have hc : ofQ phaseC<𝟘 := by
        unfold phaseC
        rw [ofQ_neg]
        have hh := ofQ_lt_ofQ threeQuarter_pos
        rw [ofQ_zero] at hh
        have h' := TreeR.add_lt_add_right (-ofQ threeQuarterQ) hh
        rwa [zero_add,add_neg_cancel] at h'
      have h := TreeR.mul_lt_mul_of_pos_left hq hc
      rw [mul_zero] at h
      have hi := TreeR.add_lt_add_right (ofQ quarterQ*ofQ phaseC) h
      rw [zero_add] at hi
      have hh := TreeR.lt_trans hi h
      rw [mul_comm (ofQ quarterQ) (ofQ phaseC)] at hh
      rw [mul_comm (ofQ phaseC) (ofQ quarterQ)]
      exact hh
    have h' := TreeR.mul_lt_mul_of_pos_left r162SqrtSevenReal_pos h
    rwa [mul_comm r162SqrtSevenReal,mul_zero] at h'

theorem inside (c : Child (r248Arity o)) (n : TreeN) :
        -(𝟙:F)≤(phaseRead n).1 ∧ (phaseRead n).1≤𝟙 := by
    have h := unit_coord_bounds (phaseRead n) (phase_unit c n)
    have h' := TreeR.neg_le_neg h.2.1
    rw [neg_neg] at h'
    exact ⟨h',h.1⟩

theorem principal_angle_decreases (c : Child (r248Arity o)) :
        normalizedAngle (phaseRead two).1<normalizedAngle (phaseRead one).1 :=
    real_angle_strict _ _ (inside c one) (inside c two) real_increases

def angleDurationCandidate (z : C) : F :=
    ofQ (eps (K := QStar) (s (s (s o))))*(pi*normalizedAngle z.1)

theorem candidate_decreases (c : Child (r248Arity o)) :
        angleDurationCandidate (phaseRead two)<angleDurationCandidate (phaseRead one) := by
    have h := TreeR.mul_lt_mul_of_pos_left pi_pos (principal_angle_decreases c)
    have h' : (𝟘:F)<ofQ (eps (K := QStar) (s (s (s o)))) := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ (eps_pos _)
    exact TreeR.mul_lt_mul_of_pos_left h' h

def actualRead (p : OmegaNode o) (c : Child (r248Arity o)) (n : TreeN) : C :=
    ffFoilAdjacentRead p o c (omegaHaarCompletion_responseIterate p (r249Base p o)
      (r249Deep p o (s o) [c]) n (ffFoilAdjacentChart p o c 𝟙 𝟘))

theorem actual_read (p : OmegaNode o) (c : Child (r248Arity o)) (n : TreeN) :
        actualRead p c n=phaseRead n := phase_actual_read p c n

theorem actual_forward_sign_and_angle (p : OmegaNode o) (c : Child (r248Arity o)) :
        P one two ∧ 𝟘<(actualRead p c one).2 ∧ (actualRead p c two).2<𝟘 ∧
        angleDurationCandidate (actualRead p c two)<angleDurationCandidate (actualRead p c one) := by
    rw [actual_read p c one,actual_read p c two]
    exact ⟨TreeN.lt_succ_self _,first_ordinate_pos,second_ordinate_neg,candidate_decreases c⟩

theorem no_elapsed_clock_of_candidate (p : OmegaNode o) (c : Child (r248Arity o)) :
        ¬(∀ m n, P m n → angleDurationCandidate (actualRead p c m)≤angleDurationCandidate (actualRead p c n)) := by
    intro h
    have h' := actual_forward_sign_and_angle p c
    exact TreeR.not_lt_of_le (h one two h'.1) h'.2.2.2

end CNNA.OrbitClockObstruction
