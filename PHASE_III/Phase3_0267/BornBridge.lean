import Phase3_0189.GenesisDRPExclusiveRecord
import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace LocalStar.Rootless.RegisterTransfer
open CNNA.PaperFNativeBinary
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o

private theorem sum_sq (x y : R) :
    (x+y)*(x+y)+(x + -y)*(x + -y) = (x*x+y*y)+(x*x+y*y) := by
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [x,y]) (show polyCheck
      ((X+Y)*(X+Y)+(X + -Y)*(X + -Y)) ((X*X+Y*Y)+(X*X+Y*Y)) = true from by decide +kernel)

theorem calibrated_phase_weight (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (j : Child (r248Arity o)) (k n : TreeN) :
    let z := phasePoint (phaseOrbit k)
    let a := z.1+z.2
    let b := z.1+ -z.2
    let G := ffDRPRecordGain g f
    let en := omegaHaarCompletion_energy p (ffDRPSourceOnly p g f a b)
    en = G+G ∧ ffDRPRecordE p g f a b n false = en*eval (weight k) ∧
      ffDRPRecordE p g f a b n true = en*eval (counterWeight k) := by
    dsimp only
    let z := phasePoint (phaseOrbit k)
    let a := z.1+z.2
    let b := z.1+ -z.2
    let G := ffDRPRecordGain g f
    let en := omegaHaarCompletion_energy p (ffDRPSourceOnly p g f a b)
    change en = G+G ∧ ffDRPRecordE p g f a b n false = en*eval (weight k) ∧
      ffDRPRecordE p g f a b n true = en*eval (counterWeight k)
    have hu := phase_unit j k
    change z.1*z.1+z.2*z.2 = 𝟙 at hu
    have he := ff_drp_source_calibrated_register_energy p g h f hf a b n
    change ffDRPRecordE p g f a b n false = G*(a*a) ∧ ffDRPRecordE p g f a b n true = G*(b*b) at he
    have ht := ff_drp_calibrated_source_energy p g h f hf a b
    change en = G*(a*a)+G*(b*b) at ht
    have hh : a*a+b*b = 𝟙+𝟙 := by
        change (z.1+z.2)*(z.1+z.2)+(z.1 + -z.2)*(z.1 + -z.2) = 𝟙+𝟙
        rw [sum_sq,hu]
    rw [← left_distrib,hh,left_distrib,mul_one] at ht
    have hc : (G+G)*c109Half = G := by
        rw [right_distrib,← left_distrib,c109_half_double,mul_one]
    have hl : ffDRPRecordE p g f a b n false = en*eval (weight k) := by
        rw [he.1,ht,weight_square j]
        change G*(a*a) = (G+G)*((a*a)*c109Half)
        rw [← mul_assoc (G+G) (a*a) c109Half,mul_comm (G+G) (a*a),mul_assoc,hc,mul_comm (a*a) G]
    have hw : eval (weight k)+eval (counterWeight k) = 𝟙 := by
        rw [← eval_add,weights_complement,eval_const,ofQ_one]
    refine ⟨ht,hl,?_⟩
    apply add_left_cancel (a := ffDRPRecordE p g f a b n false)
    calc
        _ = en := by
            rw [he.1,he.2,← left_distrib,hh,left_distrib,mul_one,ht]
        _ = _ := by rw [hl,← left_distrib,hw,mul_one]

end LocalStar.Rootless.RegisterTransfer
