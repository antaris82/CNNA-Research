import Rootless_Global.G553HaarCompletionRealScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

/-- R60 candidate, deliberately outside the productive Lake graph.
    No new kernel verification is asserted. -/
theorem r60_omegaRealTailTight_scale
    (r : TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealTailTight U) : OmegaRealTailTight (omegaRealScale r U) := by
  induction r using TreeR.ind_mkR with
  | h c =>
    intro k
    let C := omegaHaarNamedScalarBound (mulSeq c c)
    let j := omegaCylinderTraceModulus C k
    obtain ⟨A, hA, hUA⟩ := hU j
    refine ⟨A, hA, ?_⟩
    intro F hF
    rw [omegaRealExterior_sum_scale]
    have hb : TreeR.mkR c * TreeR.mkR c ≤ TreeR.ofQ C := by
      rw [TreeR.mul_mk]
      exact omegaHaarNamedScalarBound_le (mulSeq c c)
    have ht := TreeR.mul_le_mul_of_nonneg_left
      (omegaReal_square_nonneg (TreeR.mkR c)) (hUA F hF)
    have he := TreeR.mul_le_mul_of_nonneg_left
      (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) hb
    rw [mul_comm (TreeR.ofQ (eps j)) (TreeR.mkR c * TreeR.mkR c),
      mul_comm (TreeR.ofQ (eps j)) (TreeR.ofQ C), ← TreeR.ofQ_mul] at he
    apply TreeR.le_trans ht (TreeR.le_trans he _)
    apply TreeR.ofQ_le_ofQ
    exact TOField.le_trans
      (omegaCylinderTraceModulus_bound C
        (omegaHaarNamedScalarBound_nonneg (mulSeq c c)) k j (TreeN.le_refl _))
      (epsq_le_eps k)

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r60_omegaRealTailTight_scale
