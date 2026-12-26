import Phase3_0267.PhaseRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling LocalStar.Rootless.PortBridge
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "G" => ffDRPRecordGain apparatus u
local notation "H" => halfPower (s (s u))
local notation "R" => nativeOutletSurvival o

theorem same_rotor : z (u+u) = (cl104A o,cl104Beta o) := by
  unfold z
  rw [phase_power apparatus.out]
  exact cl104_two_tick o

theorem binary_channels :
    cl104A o = ofQ H ∧ cl104Beta o = ofQ (-(H+H+H))*r162SqrtSevenReal := by
  constructor
  · have hh : ((𝟙 : F)+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))*ofQ H = 𝟙 := by
      have ht : H+H = quarterQ := eps_succ_add (s u)
      rw [mul_assoc,mul_assoc (𝟙+𝟙) (𝟙+𝟙),right_distrib 𝟙 𝟙 (ofQ H),
        one_mul,← ofQ_add,ht,right_distrib 𝟙 𝟙 (ofQ quarterQ),one_mul,
        ← ofQ_add,quarter_double,right_distrib,one_mul,← ofQ_add,half_double,ofQ_one]
    rw [cl104_a_closed,binary_lambda]
    change 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) * (ofQ H * (𝟙 + -ofQ H))) = _
    rw [← mul_assoc,hh,one_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  · have hb : quarterQ*phaseC+phaseC*quarterQ = -(H+H+H) :=
      by
        have hq : H+H = quarterQ := eps_succ_add (s u)
        have dh (t : QStar) : halfQ*(t+t) = t := by
          rw [left_distrib,← right_distrib,half_double,one_mul]
        have h1 : halfQ*quarterQ = H := by rw [← hq,dh]
        have h2 : halfQ*halfQ = quarterQ := by
          exact (congrArg (fun x : QStar => halfQ*x) quarter_double.symm).trans (dh quarterQ)
        rw [mul_comm phaseC quarterQ,← right_distrib,quarter_double,phaseC,mul_neg,
          threeQuarterQ,left_distrib,h1,h2,add_comm H quarterQ,hq]
    unfold cl104Beta cl104S cl104C
    rw [binary_first,binary_second apparatus.out,mul_right_comm (ofQ quarterQ),
      ← mul_assoc (ofQ phaseC),← right_distrib,← ofQ_mul,← ofQ_mul,← ofQ_add,hb]

theorem one_lag (p : N) (k n m : TreeN) :
    contrast p (k+u) m = ofQ H * contrast p k n +
      (ofQ ((H+H+H)+(H+H+H))*r162SqrtSevenReal) * clockRead p k n := by
  rw [two_times p k u n m,same_rotor]
  dsimp only
  rw [binary_channels.1,binary_channels.2,ofQ_neg,neg_mul,← neg_add,
    neg_mul,mul_neg,neg_neg,ofQ_add (H+H+H),right_distrib _ _ r162SqrtSevenReal]

private theorem pair_square (x y : F) : (x*y)*(x*y) = (x*x)*(y*y) := by
  rw [← mul_assoc, mul_right_comm x y x, mul_assoc (x*x)]

theorem survival_from_clock (p : N) (n : TreeN) :
    clockRead p u n * clockRead p u n = G*G*R ∧
    contrast p u n * contrast p u n = (G+G)*(G+G)*(𝟙 + -R) ∧
    R = ofQ (H*H) := by
  have hb : cl104Beta o * cl104Beta o = 𝟙 + -R := by
    have hh := congrArg (fun x : F => x + -R) (cl104_beta_sq o)
    change cl104Beta o * cl104Beta o + R + -R = _ at hh
    rwa [add_assoc,add_neg_cancel,add_zero] at hh
  rw [(clock_quadratures p u n).1,(clock_quadratures p u n).2,same_rotor]
  dsimp only
  rw [neg_mul,mul_neg,neg_neg,pair_square,pair_square (G+G),hb]
  refine ⟨rfl,rfl,?_⟩
  unfold nativeOutletSurvival
  rw [binary_channels.1,ofQ_mul]

end CNNA.PaperETemporal
