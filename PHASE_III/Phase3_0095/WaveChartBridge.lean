import Phase3_0095.ShellWaveTransport
import Phase3_0092.WaveCore

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

open Energy PolyId

private theorem parameterSquare (k r : QStar) : (k*r)*(k*r) = k*k*(r*r) := by
    rw [← mul_assoc, mul_right_comm k r k, mul_assoc (k*k)]

theorem cnnaWaveA_chart (k r : QStar) :
    cnnaWaveA k (r*r) = cnnaCayleyCos ((k*r)*(k*r)) := by
    unfold cnnaWaveA cnnaCayleyCos
    rw [parameterSquare]

theorem cnnaWaveB_chart (k r : QStar) :
    r*cnnaWaveB k (r*r) = cnnaCayleySin (k*r) := by
    unfold cnnaWaveB cnnaCayleySin
    rw [parameterSquare, ← mul_assoc, mul_comm r (k+k), right_distrib]

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def P : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))

private theorem firstCert :
    polyCheck (A*P + -(R*R*B*X)) (A*P + -((R*B)*(R*X))) = true := by decide +kernel

private theorem secondCert :
    polyCheck (R*(A*X+B*P)) ((R*B)*P+A*(R*X)) = true := by decide +kernel

theorem cnnaWaveMode_in_chart (k r x p : QStar) :
    let a := cnnaCayleyCos ((k*r)*(k*r))
    let b := cnnaCayleySin (k*r)
    let z := cnnaWaveMode k (r*r) x p
    z.2 = a*p + -(b*(r*x)) ∧ r*z.1 = b*p + a*(r*x) := by
    dsimp only [cnnaWaveMode]
    rw [← cnnaWaveA_chart, ← cnnaWaveB_chart]
    exact ⟨polyCheck_sound (lookup [cnnaWaveA k (r*r),cnnaWaveB k (r*r),r,x,p]) firstCert,
        polyCheck_sound (lookup [cnnaWaveA k (r*r),cnnaWaveB k (r*r),r,x,p]) secondCert⟩

namespace CNNAWaveTransportContext

def sourceEmbed (o : CNNAWaveTransportContext) (r : QStar) (z : QStar × QStar) :=
    o.source (TreeR.ofQ z.2) (TreeR.ofQ (r*z.1))

def targetEmbed (o : CNNAWaveTransportContext) (r : QStar) (z : QStar × QStar) :=
    o.target (TreeR.ofQ z.2) (TreeR.ofQ (r*z.1))

def phaseAcross (r s x p : QStar) : QStar × QStar :=
    (inv s * (r167BinaryWeightQ*(p+r*x)), r167BinaryWeightQ*(p + -(r*x)))

private theorem embedded_source_step (o : CNNAWaveTransportContext) (k r x p : QStar) :
    o.sourceEmbed r (cnnaWaveMode k (r*r) x p) =
        o.sourceStep (TreeR.ofQ (cnnaCayleyCos ((k*r)*(k*r)))) (TreeR.ofQ (cnnaCayleySin (k*r)))
            (TreeR.ofQ p) (TreeR.ofQ (r*x)) := by
    unfold sourceEmbed sourceStep cx cy
    obtain ⟨h1,h2⟩ := cnnaWaveMode_in_chart k r x p
    rw [h1,h2]
    simp only [TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_mul]

private theorem embedded_target_step (o : CNNAWaveTransportContext) (k r x p : QStar) :
    o.targetEmbed r (cnnaWaveMode k (r*r) x p) =
        o.targetStep (TreeR.ofQ (cnnaCayleyCos ((k*r)*(k*r)))) (TreeR.ofQ (cnnaCayleySin (k*r)))
            (TreeR.ofQ p) (TreeR.ofQ (r*x)) := by
    unfold targetEmbed targetStep cx cy
    obtain ⟨h1,h2⟩ := cnnaWaveMode_in_chart k r x p
    rw [h1,h2]
    simp only [TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_mul]

private theorem phaseAcross_x (r s x p : QStar) (hs : s ≠ 𝟘) :
    TreeR.ofQ (s*(phaseAcross r s x p).1) = ty (TreeR.ofQ p) (TreeR.ofQ (r*x)) := by
    unfold phaseAcross ty
    rw [← mul_assoc, TField.mul_inv_cancel' hs, one_mul, TreeR.ofQ_mul, TreeR.ofQ_add]

private theorem phaseAcross_p (r s x p : QStar) :
    TreeR.ofQ (phaseAcross r s x p).2 = tx (TreeR.ofQ p) (TreeR.ofQ (r*x)) := by
    unfold phaseAcross tx
    rw [TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_neg]

theorem transport_embedded_wave_iff (o : CNNAWaveTransportContext) (k l r s x p : QStar)
    (hs : s ≠ 𝟘)
    (hne : omegaHaarCompletion_pair o.p (o.sourceEmbed r (x,p)) (o.sourceEmbed r (x,p)) ≠ 𝟘) :
    let z := phaseAcross r s x p
    o.transport (o.sourceEmbed r (cnnaWaveMode k (r*r) x p)) =
        o.targetEmbed s (cnnaWaveMode l (s*s) z.1 z.2) ↔ k*r=l*s := by
    dsimp only
    rw [o.embedded_source_step, o.embedded_target_step, phaseAcross_x r s x p hs, phaseAcross_p]
    have hn (a : QStar) : 𝟙+a*a ≠ 𝟘 :=
        ne_zero_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_self_nonneg a)))
    exact o.transport_cayley_eq_iff (k*r) (l*s) _ _ (hn _) (hn _) hne

theorem transport_embedded_wave_defect_energy (o : CNNAWaveTransportContext)
    (k l r s x p : QStar) (hs : s ≠ 𝟘) :
    let z := phaseAcross r s x p
    let V := omegaHaarCompletion_difference o.p
        (o.transport (o.sourceEmbed r (cnnaWaveMode k (r*r) x p)))
        (o.targetEmbed s (cnnaWaveMode l (s*s) z.1 z.2))
    omegaHaarCompletion_pair o.p V V =
        stepGap (TreeR.ofQ (cnnaCayleyCos ((k*r)*(k*r)))) (TreeR.ofQ (cnnaCayleySin (k*r)))
          (TreeR.ofQ (cnnaCayleyCos ((l*s)*(l*s)))) (TreeR.ofQ (cnnaCayleySin (l*s))) *
          omegaHaarCompletion_pair o.p (o.sourceEmbed r (x,p)) (o.sourceEmbed r (x,p)) := by
    dsimp only
    rw [o.embedded_source_step, o.embedded_target_step, phaseAcross_x r s x p hs, phaseAcross_p]
    exact o.defect_energy _ _ _ _ (TreeR.ofQ p) (TreeR.ofQ (r*x))

end CNNAWaveTransportContext
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaWaveA_chart
#print axioms LocalStar.Rootless.cnnaWaveB_chart
#print axioms LocalStar.Rootless.cnnaWaveMode_in_chart
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.sourceEmbed
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.targetEmbed
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.phaseAcross
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_iff
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_defect_energy
