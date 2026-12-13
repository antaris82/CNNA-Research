import Phase3_0096.WaveFiniteBudget

open CSR CRing TField TOField
namespace LocalStar.Rootless

open PolyId

def cnnaActionContinuantPair (a : QStar) : TreeN → QStar × QStar
    | [] => (𝟘,𝟙)
    | _::n =>
        let d := cnnaActionContinuantPair a n
        (d.2,(a+a)*d.2 + -d.1)

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def L : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def P : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def X1 : PE := A*X+B*P
private def P1 : PE := A*P + -(L*B*X)

private theorem recurrenceCert :
    polyCheck (A*X1+B*P1) ((A+A)*X1 + -((A*A+L*(B*B))*X)) = true := by decide +kernel

theorem cnnaMode_position_recurrence (k rate : QStar) (n : TreeN) (z : QStar × QStar)
    (h : 𝟙+k*k*rate ≠ 𝟘) :
    let a := cnnaWaveA k rate
    (p3ctWaveIterate k rate (TreeN.succ (TreeN.succ n)) z).1 =
        (a+a)*(p3ctWaveIterate k rate (TreeN.succ n) z).1 + -(p3ctWaveIterate k rate n z).1 := by
    let x := (p3ctWaveIterate k rate n z).1
    let p := (p3ctWaveIterate k rate n z).2
    let a := cnnaWaveA k rate
    let b := cnnaWaveB k rate
    change a*(a*x+b*p)+b*(a*p + -(rate*b*x)) = (a+a)*(a*x+b*p)+ -x
    have hc : a*(a*x+b*p)+b*(a*p + -(rate*b*x)) =
        (a+a)*(a*x+b*p)+ -((a*a+rate*(b*b))*x) :=
        polyCheck_sound (lookup [a,b,rate,x,p]) recurrenceCert
    rw [show a*a+rate*(b*b)=𝟙 from cnnaWaveCayley_unit k rate h, one_mul] at hc
    exact hc

private theorem scaleRecurrence (a u v d : QStar) :
    (a+a)*(d*v) + -(d*u) = d*((a+a)*v + -u) := by
    rw [left_distrib, mul_neg, mul_left_comm (a+a) d v]

theorem cnnaMode_endpoint_coefficient (k rate p : QStar) (n : TreeN)
    (h : 𝟙+k*k*rate ≠ 𝟘) :
    let a := cnnaWaveA k rate
    let b := cnnaWaveB k rate
    (p3ctWaveIterate k rate n (𝟘,p)).1 = (b*p)*(cnnaActionContinuantPair a n).1 ∧
        (p3ctWaveIterate k rate (TreeN.succ n) (𝟘,p)).1 = (b*p)*(cnnaActionContinuantPair a n).2 := by
    let a := cnnaWaveA k rate
    let b := cnnaWaveB k rate
    induction n with
    | nil =>
        constructor
        · change (𝟘 : QStar) = (b*p)*𝟘
          rw [mul_zero]
        · change a*𝟘+b*p = (b*p)*𝟙
          rw [mul_zero, zero_add, mul_one]
    | cons c n ih =>
        cases c
        constructor
        · exact ih.2
        · change (p3ctWaveIterate k rate (TreeN.succ (TreeN.succ n)) (𝟘,p)).1 =
              (b*p)*((a+a)*(cnnaActionContinuantPair a n).2 + -(cnnaActionContinuantPair a n).1)
          rw [cnnaMode_position_recurrence k rate n (𝟘,p) h, ih.2, ih.1]
          exact scaleRecurrence a _ _ (b*p)

theorem cnnaBinary_resonance (x p : QStar) :
    (p3ctWaveIterate 𝟙 𝟙 TreeN.two (x,p)).1 = -x := by
    have hden : (𝟙 + 𝟙*𝟙*𝟙 : QStar) ≠ 𝟘 := by
        rw [one_mul, one_mul]
        exact two_ne_zero'
    have hA : cnnaWaveA 𝟙 𝟙 = 𝟘 := by
        unfold cnnaWaveA
        rw [one_mul, one_mul, add_neg_cancel, zero_mul]
    have h := cnnaMode_position_recurrence 𝟙 𝟙 TreeN.zero (x,p) hden
    dsimp only at h
    rw [hA, zero_add, zero_mul, zero_add] at h
    exact h

def cnnaModeAction (k rate x y : QStar) : QStar :=
    let quarter := inv ((𝟙+𝟙)*(𝟙+𝟙) : QStar)
    quarter*(inv k*((y + -x)*(y + -x)) + -(k*rate*((x+y)*(x+y))))

private theorem zeroEndpointCert :
    polyCheck
        (A*((X*X) + -((PE.one+PE.one)*(X*X))) + A*(((-X)*(-X)) + -((PE.one+PE.one)*(X*X))))
        (-((A+A)*(X*X))) = true := by decide +kernel

theorem cnnaBinary_two_step_action_decrease (d : QStar) :
    cnnaModeAction 𝟙 (𝟙+𝟙) 𝟘 d + cnnaModeAction 𝟙 (𝟙+𝟙) d 𝟘 =
        -((inv (𝟙+𝟙 : QStar))*(d*d)) := by
    let fourInv := inv ((𝟙+𝟙)*(𝟙+𝟙) : QStar)
    have hqu : fourInv+fourInv = inv (𝟙+𝟙 : QStar) := by
        let t := (𝟙+𝟙 : QStar)
        change inv (t*t) + inv (t*t) = inv t
        have hn : t ≠ 𝟘 := two_ne_zero'
        rw [TOField.inv_mul_distrib hn hn]
        calc
            inv t*inv t + inv t*inv t = (𝟙+𝟙)*(inv t*inv t) := by
                rw [right_distrib, one_mul]
            _ = inv t := by
                change t*(inv t*inv t) = inv t
                rw [← mul_assoc, TField.mul_inv_cancel' hn, one_mul]
    unfold cnnaModeAction
    simp only [inv_one, one_mul, neg_zero, add_zero, zero_add]
    have h :
        fourInv*(d*d+ -((𝟙+𝟙)*(d*d))) +
            fourInv*((-d)*(-d)+ -((𝟙+𝟙)*(d*d))) = -((fourInv+fourInv)*(d*d)) :=
        polyCheck_sound (lookup [fourInv,𝟘,𝟘,d]) zeroEndpointCert
    rw [hqu] at h
    exact h

theorem cnnaBinary_zero_path_not_minimum (d : QStar) (hd : d ≠ 𝟘) :
    cnnaModeAction 𝟙 (𝟙+𝟙) 𝟘 d + cnnaModeAction 𝟙 (𝟙+𝟙) d 𝟘 <
        cnnaModeAction 𝟙 (𝟙+𝟙) 𝟘 𝟘 + cnnaModeAction 𝟙 (𝟙+𝟙) 𝟘 𝟘 := by
    rw [cnnaBinary_two_step_action_decrease d, cnnaBinary_two_step_action_decrease 𝟘,
        mul_zero, mul_zero, neg_zero]
    have ht : (𝟘 : QStar) < 𝟙+𝟙 := lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    have h := TOField.neg_lt_neg (mul_pos (inv_pos ht) (mul_self_pos hd))
    rw [neg_zero] at h
    exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaMode_position_recurrence
#print axioms LocalStar.Rootless.cnnaMode_endpoint_coefficient
#print axioms LocalStar.Rootless.cnnaBinary_resonance
#print axioms LocalStar.Rootless.cnnaBinary_two_step_action_decrease
#print axioms LocalStar.Rootless.cnnaBinary_zero_path_not_minimum

#print axioms LocalStar.Rootless.cnnaActionContinuantPair
#print axioms LocalStar.Rootless.cnnaModeAction
