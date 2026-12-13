import Phase3_0001.CompletionContracts
import ConsolidatedR73.HilbertBridges

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem p3b_projection_contraction (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (R X) ≤ omegaHaarCompletion_energy p X := by
  have h := TreeR.add_le_add_left (omegaHaarCompletion_energy p (R X))
    (omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_difference p X (R X)))
  rw [add_zero,p3_projection_energy_split p R hR hi X] at h
  exact h

theorem p3b_projection_error_split (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p B (R A)) =
      omegaHaarCompletion_energy p (R (omegaHaarCompletion_difference p B A)) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p B (R B)) := by
  let Y := omegaHaarCompletion_difference p B (R A)
  have hr : R Y = R (omegaHaarCompletion_difference p B A) := by
    unfold Y
    rw [r165SelfAdjoint_difference p R hR B (R A),hi A,r165SelfAdjoint_difference p R hR B A]
  have hd : omegaHaarCompletion_difference p Y (R Y) = omegaHaarCompletion_difference p B (R B) := by
    apply omegaHaarCompletion_pair_ext p
    intro C
    unfold Y
    rw [r165SelfAdjoint_difference p R hR B (R A),hi A,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    exact CRing.sub_sub_sub_cancel _ _ _
  have hs := p3_projection_energy_split p R hR hi Y
  rw [hd,hr] at hs
  exact hs.symm

theorem p3b_compression_error_bound (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X)
    (a d : OmegaHaarAnchorIndex) (j : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    r73HaarSqDist p (omegaHaarCompletion_responseIterate p a d j X) (p3Observed p R a d j X) ≤
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p X (R X)) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
        (omegaHaarCompletion_responseIterate p a d j X) (R (omegaHaarCompletion_responseIterate p a d j X))) := by
  unfold r73HaarSqDist p3Observed
  rw [p3b_projection_error_split p R hR hi,
    ← p3_iter_difference p a d j X (R X)]
  apply TreeR.add_le_add_right
  have h := p3b_projection_contraction p R hR hi
    (omegaHaarCompletion_responseIterate p a d j (omegaHaarCompletion_difference p X (R X)))
  rw [omegaHaarCompletion_responseIterate_energy] at h
  exact h

theorem p3b_finite_compression_converges (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (j : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarCompletionConverges p
      (fun n => p3Observed p (r164EdgeProjection p (omegaEdgeExhaustion n)) a d j X)
      (omegaHaarCompletion_responseIterate p a d j X) := by
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  obtain ⟨N,hN⟩ := p3_exhaustion_residual_small p X (TreeN.succ k)
  obtain ⟨M,hM⟩ := p3_exhaustion_residual_small p (omegaHaarCompletion_responseIterate p a d j X) (TreeN.succ k)
  refine ⟨N+M,fun n hn => ?_⟩
  have hnN := TreeN.le_trans (TreeN.le_add N M) hn
  have hNM : TreeN.PathLE M (N+M) := by
    rw [TreeN.add_comm N M]
    exact TreeN.le_add M N
  have hnM := TreeN.le_trans hNM hn
  have h := p3b_compression_error_bound p (r164EdgeProjection p (omegaEdgeExhaustion n))
    (r164EdgeProjection_selfAdjoint p _) (r164EdgeProjection_idem p _ (omegaEdgeExhaustion_nodup n)) a d j X
  have hs := TreeR.add_le_add (hN n hnN) (hM n hnM)
  rw [← TreeR.ofQ_add,eps_succ_add] at hs
  exact TreeR.le_trans h hs

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3b_projection_contraction
#print axioms LocalStar.Rootless.p3b_projection_error_split
#print axioms LocalStar.Rootless.p3b_compression_error_bound
#print axioms LocalStar.Rootless.p3b_finite_compression_converges
