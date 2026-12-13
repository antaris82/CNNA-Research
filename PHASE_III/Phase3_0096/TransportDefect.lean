import Phase3_0095.WaveTransportGap

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
namespace CNNAWaveTransportContext

theorem p3ct_stepGap_ofQ (a b c d : QStar) :
    stepGap (TreeR.ofQ a) (TreeR.ofQ b) (TreeR.ofQ c) (TreeR.ofQ d) =
      TreeR.ofQ ((a + -c)*(a + -c)+(b + -d)*(b + -d)) := by
  unfold stepGap
  simp only [TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_neg]

theorem p3ct_transport_wave_scaled_defect (o : CNNAWaveTransportContext)
    (k l r s x p : QStar) (hs : s ≠ 𝟘) :
    let z := phaseAcross r s x p
    let V := omegaHaarCompletion_difference o.p
      (o.transport (o.sourceEmbed r (cnnaWaveMode k (r*r) x p)))
      (o.targetEmbed s (cnnaWaveMode l (s*s) z.1 z.2))
    let u := k*r
    let v := l*s
    TreeR.ofQ ((𝟙+u*u)*(𝟙+v*v)) * omegaHaarCompletion_pair o.p V V =
      TreeR.ofQ (((𝟙+𝟙)*(𝟙+𝟙))*((u + -v)*(u + -v))) *
        omegaHaarCompletion_pair o.p (o.sourceEmbed r (x,p)) (o.sourceEmbed r (x,p)) := by
  dsimp only
  rw [o.transport_embedded_wave_defect_energy k l r s x p hs,p3ct_stepGap_ofQ,← mul_assoc,← TreeR.ofQ_mul]
  rw [p3cs_cayley_gap_closed]

end CNNAWaveTransportContext
end LocalStar.Rootless

#print axioms LocalStar.Rootless.CNNAWaveTransportContext.p3ct_stepGap_ofQ
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.p3ct_transport_wave_scaled_defect
