import Phase3_0161.GenesisStoredPhaseGeometry
import Phase3_0158.SharedRecordBankShadow
import Phase3_0154.SharedRecordAutonomousDualInlet

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "J" => omegaHaarCompletion_add
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "F" => TreeR.ofQ
local notation "s" => TreeN.succ
local notation "n0" => TreeN.zero
local notation "n1" => TreeN.one
local notation "n2" => TreeN.two
local notation "n3" => s n2
local notation "n4" => s n3
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "M" => ffAutoDualMark
local notation "Y" => (fun w : W => c₁::w)
local notation "R" => omegaHaarCompletion_reflection

set_option maxRecDepth 8000
set_option maxHeartbeats 600000


private theorem two_num : omegaRealTwo = (TreeR.ofQ (bankRatQ n2 n1)) := by
    change omegaRealTwo = F (bankRatQ n2 n1)
    rw [bankRat_two,TreeR.ofQ_add,TreeR.ofQ_one]
    rfl

private theorem alpha_two : omegaRealTwo * (TreeR.ofQ (bankRatQ (s n2) (s (s n2)))) = (TreeR.ofQ (bankRatQ (s n2) n2)) := by
    rw [two_num,← TreeR.ofQ_mul]
    apply congrArg F
    exact (bankRat_mul n2 n0 (s n2) (s n2)).trans
        (bankRat_rescale (s n2) n1 n2 (s n2) rfl).symm

private theorem beta_two : omegaRealTwo * (TreeR.ofQ (bankRatQ n1 (s (s (s (s (s (s n2)))))))) = (TreeR.ofQ (bankRatQ n1 (s (s n2)))) := by
    rw [two_num,← TreeR.ofQ_mul]
    apply congrArg F
    exact (bankRat_mul n2 n0 n1 (s (s (s (s (s n2)))))).trans
        (bankRat_rescale n1 (s n2) n2 (s (s (s (s (s n2))))) rfl).symm

private theorem span_factor : (TreeR.ofQ (bankRatQ (s n2) n2)) + -((TreeR.ofQ (bankRatQ n1 (s (s n2))))) + (𝟙 : TreeR QStar) = (TreeR.ofQ (bankRatQ (s (n2 * (s (s n2)))) (s (s n2)))) := by
    rw [← TreeR.ofQ_neg,← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_add]
    apply congrArg F
    have h₁ : (bankRatQ (s n2) n2) = (bankRatQ (s (s (s (s n2)))) (s (s n2))) := bankRat_rescale (s n2) n1 n2 (s n2) rfl
    have h₂ : (bankRatQ (s (s (s (s n2)))) (s (s n2))) + -(bankRatQ n1 (s (s n2))) = (bankRatQ (s (s (s n2))) (s (s n2))) := bankRat_sub (s (s (s (s n2)))) n1 (s (s (s n2))) (s (s n2)) rfl
    have h₃ : (𝟙 : QStar) = (bankRatQ (s (s n2)) (s (s n2))) :=
        bankRat_one.symm.trans (bankRat_rescale n1 n0 (s (s n2)) (s n2) rfl)
    rw [h₁,h₂,h₃,bankRat_add]
    rfl

theorem ff_stored_converted_cut_pair (o : N) (w : W) (x : H o) :
    B o (P o (ffStoredPhaseCut o w) x) (p3cvT o w (e o w)) =
        (TreeR.ofQ (bankRatQ (s (n2 * (s (s n2)))) (s (s n2)))) * B o (P o (ffStoredPhaseCut o w) x) (e o w) := by
    let u := P o (ffStoredPhaseCut o w) x
    let a := p3cvA o w (e o w)
    let b := p3cvB o w (e o w)
    let t := e o w
    let c := B o u t
    obtain ⟨ha,hb,hg⟩ := ff_bank_converter_coefficients o w
    obtain ⟨hra,hrb⟩ := ff_stored_cut_axes o w x
    rw [p3cv_word_identified]
    change B o u (p3cvLine o b (p3cvLine o a t)) = _
    rw [p3cv_line_pair, p3cv_line_pair o a t b, p3cv_line_pair o a t u]
    rw [omegaHaarCompletion_pair_comm o a t,omegaHaarCompletion_pair_comm o b t]
    change (omegaRealTwo * ((omegaRealTwo * B o t a) * B o b a + -B o t b)) * B o u b +
        -((omegaRealTwo * B o t a) * B o u a + -B o u t) = _
    have h₁ : B o t a = (TreeR.ofQ (bankRatQ (s n2) (s (s n2)))) := ha
    have h₂ : B o t b = (TreeR.ofQ (bankRatQ n1 n2)) := hb
    have h₃ : B o b a = (TreeR.ofQ (bankRatQ (s (s (s n2))) (n2 * (s (s (s (s n2))))))) := hg
    have h₄ : B o u a = -c := hra
    have h₅ : B o u b = -c := hrb
    rw [h₁,h₂,h₃,h₄,h₅]
    have hInner : ((omegaRealTwo*(TreeR.ofQ (bankRatQ (s n2) (s (s n2)))))*(TreeR.ofQ (bankRatQ (s (s (s n2))) (n2 * (s (s (s (s n2)))))))) + -(TreeR.ofQ (bankRatQ n1 n2)) = (TreeR.ofQ (bankRatQ n1 (s (s (s (s (s (s n2)))))))) := by
      rw [two_num,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
      exact congrArg F bankQ_innerB
    rw [hInner,alpha_two,beta_two]
    change (TreeR.ofQ (bankRatQ n1 (s (s n2)))) * -c + -((TreeR.ofQ (bankRatQ (s n2) n2)) * -c + -c) = (TreeR.ofQ (bankRatQ (s (n2 * (s (s n2)))) (s (s n2)))) * c
    rw [mul_neg,mul_neg,neg_add,neg_neg,neg_neg,← neg_mul,add_comm (-((TreeR.ofQ (bankRatQ n1 (s (s n2)))))*c),
        ← span_factor,right_distrib,right_distrib,one_mul,add_right_comm]

private theorem half_q : inv (r249P n0) = (bankRatQ n1 n2) := by
    unfold bankRatQ
    change inv (natCast n2 : QStar) = (natCast n1 : QStar) * inv (natCast n2)
    rw [natCast_one,one_mul]

private theorem sixth_q : r248CEnergy n0 n2 = (bankRatQ n1 (s (s (s (s n2))))) := by
    rw [p3front_quaternary_energy]
    unfold bankRatQ
    change inv (natCast (s (s (s (s n2)))) : QStar) = (natCast n1 : QStar) * inv (natCast (s (s (s (s n2)))))
    rw [natCast_one,one_mul]

private theorem mul24 : (bankRatQ n1 n2) * (bankRatQ n1 n2) = (bankRatQ n1 (s (s n2))) := bankRat_mul n1 n1 n1 n1

private theorem q96 :
    (bankRatQ n1 n2) * (bankRatQ n1 n2) * ((bankRatQ n1 n2) * (bankRatQ n1 n2) * (bankRatQ n1 (s (s (s (s n2)))))) = (bankRatQ n1 (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2))))))))) := by
    have h₁ : (bankRatQ n1 (s (s n2))) * (bankRatQ n1 (s (s (s (s n2))))) = (bankRatQ n1 (n2 * (n2 * (s (s (s (s n2))))))) := bankRat_mul n1 (s n2) n1 (s (s (s n2)))
    rw [mul24,h₁]
    exact bankRat_mul n1 (s n2) n1 (s (n2 * (s (n2 * (s (s (s n2)))))))

private theorem q192 :
    (bankRatQ n1 n2) * (bankRatQ n1 n2) * (-((bankRatQ n1 n2) * ((bankRatQ n1 n2) * (bankRatQ n1 n2))) * (bankRatQ n1 (s (s (s (s n2)))))) = -((bankRatQ n1 (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2))))))))))) := by
    have h₁ : (bankRatQ n1 n2) * (bankRatQ n1 (s (s n2))) = (bankRatQ n1 (s (s (s (s (s (s n2))))))) := bankRat_mul n1 n1 n1 (s n2)
    have h₂ : (bankRatQ n1 (s (s (s (s (s (s n2))))))) * (bankRatQ n1 (s (s (s (s n2))))) = (bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) := bankRat_mul n1 (s (s (s (s (s n2))))) n1 (s (s (s n2)))
    have h₃ : (bankRatQ n1 (s (s n2))) * (bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) = (bankRatQ n1 (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))) := bankRat_mul n1 (s n2) n1 (s (n2 * (s (n2 * (s (n2 * (s (s (s n2)))))))))
    rw [neg_mul,mul_neg,mul24,h₁,h₂,h₃]

theorem ff_stored_phase_own_read (o : N) (w : W) :
    B o (e o (Y w)) (R o (ffStoredPhaseCut o w) (e o (Y w))) = -((TreeR.ofQ (bankRatQ (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        ff_stored_deep_self,p3da_binary_mode_unit,half_q,sixth_q,two_num]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_one,← TreeR.ofQ_add]
    apply congrArg F
    have hm : (bankRatQ n2 n1) * (bankRatQ n1 (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2))))))))) = (bankRatQ n2 (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2))))))))) := bankRat_mul n2 n0 n1 (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s n2)))))))))))
    have hs : (bankRatQ n2 (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2))))))))) = (bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) := (bankRat_rescale n1 (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) n2 (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))))) rfl).symm
    have h₁ : (𝟙 : QStar) = (bankRatQ (n2 * (n2 * (n2 * (s (s (s (s n2))))))) (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) :=
        bankRat_one.symm.trans (bankRat_rescale n1 n0 (n2 * (n2 * (n2 * (s (s (s (s n2))))))) (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) rfl)
    have h₂ : (bankRatQ (n2 * (n2 * (n2 * (s (s (s (s n2))))))) (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) + -(bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) = (bankRatQ (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) := bankRat_sub (n2 * (n2 * (n2 * (s (s (s (s n2))))))) n1 (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) (n2 * (n2 * (n2 * (s (s (s (s n2))))))) rfl
    rw [q96,hm,hs,h₁,← neg_neg ((bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2)))))))) + -(bankRatQ (n2 * (n2 * (n2 * (s (s (s (s n2))))))) (n2 * (n2 * (n2 * (s (s (s (s n2))))))))),neg_add,neg_neg,add_comm (-(bankRatQ n1 (n2 * (n2 * (n2 * (s (s (s (s n2))))))))),h₂]

theorem ff_stored_phase_cross_read (o : N) (w : W) :
    B o (e o (Y w)) (R o (ffStoredPhaseCut o w) (p3cvT o w (e o w))) = -((TreeR.ofQ (bankRatQ (s n2) (n2 * (n2 * (n2 * (n2 * (s (s (s (s (s (s n2))))))))))))) := by
    have hzero : B o (e o (Y w)) (p3cvT o w (e o w)) = 𝟘 := by
      rw [← show P o (r249Base o n0) (e o (Y w)) = _ from p3da_binary_mode_fixed o (Y w),
        omegaHaarCompletion_reminimize_selfAdjoint,ff_bank_converter_binary_dark,
        omegaHaarCompletion_pair_zero_right]
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hzero,
        neg_zero,add_zero,← omegaHaarCompletion_reminimize_selfAdjoint,ff_stored_converted_cut_pair,
        omegaHaarCompletion_reminimize_selfAdjoint,ff_stored_deep_pair]
    rw [two_num,half_q,sixth_q]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg]
    apply congrArg F
    have h₁ : (bankRatQ (s (n2 * (s (s n2)))) (s (s n2))) * (bankRatQ n1 (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))) = (bankRatQ (s (n2 * (s (s n2)))) (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))))) := bankRat_mul (s (n2 * (s (s n2)))) (s n2) n1 (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s n2)))))))))))))
    have h₂ : (bankRatQ n2 n1) * (bankRatQ (s (n2 * (s (s n2)))) (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))))) = (bankRatQ (n2 * (s (n2 * (s (s n2))))) (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))))) := bankRat_mul n2 n0 (s (n2 * (s (s n2)))) (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s n2)))))))))))))))))
    have h₃ : (bankRatQ (n2 * (s (n2 * (s (s n2))))) (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (n2 * (s (s (s (s n2)))))))))))) = (bankRatQ (s n2) (n2 * (n2 * (n2 * (n2 * (s (s (s (s (s (s n2))))))))))) := (bankRat_rescale (s n2) (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s (s (s n2))))))))))))) (s (s (s (s n2)))) (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))))))))))) rfl).symm
    rw [q192,mul_neg,mul_neg,h₁,h₂,h₃]

def ffStoredOwnReadScalar : TreeR QStar := -((TreeR.ofQ (bankRatQ (s (n2 * (s (n2 * (s (n2 * (s (s (s n2))))))))) (n2 * (n2 * (n2 * (s (s (s (s n2))))))))))
def ffStoredCrossReadScalar : TreeR QStar := -((TreeR.ofQ (bankRatQ (s n2) (n2 * (n2 * (n2 * (n2 * (s (s (s (s (s (s n2)))))))))))))

theorem ff_stored_phase_named_reads (o : N) (w : W) :
    B o (e o (Y w)) (R o (ffStoredPhaseCut o w) (e o (Y w))) = ffStoredOwnReadScalar ∧
    B o (e o (Y w)) (R o (ffStoredPhaseCut o w) (p3cvT o w (e o w))) = ffStoredCrossReadScalar :=
    ⟨ff_stored_phase_own_read o w,ff_stored_phase_cross_read o w⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_converted_cut_pair
#print axioms LocalStar.Rootless.ff_stored_phase_own_read
#print axioms LocalStar.Rootless.ff_stored_phase_cross_read


#print axioms LocalStar.Rootless.ff_stored_phase_named_reads
