-- R68D: UNVERIFIED CANDIDATE. Source-adapted from the kernel-checked R67C lower-bound proof.
-- A pinned strong limit, with no Haar representation of that limit, already yields a TreeR limit.
import ConsolidatedR67.HaarCompletenessSandwich
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

/-- Problem A: every class-valued explicitly modulated Cauchy sequence admits a pinned strong limit. -/
def r68D_PinnedStrongComplete (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
      ∃ U : OmegaPinnedRealEnergyCarrier p,
        OmegaPinnedRealStrongConverges
          (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) U

/-- Candidate: already problem A forces unrestricted completeness of TreeR (no B). -/
theorem r68D_unrestricted_of_pinnedStrongComplete (p : OmegaNode TreeN.zero)
    (H : r68D_PinnedStrongComplete p) : TreeR.UnrestrictedCompleteness QStar := by
  intro f ν hf
  obtain ⟨A0, hA0⟩ := r67C_U0_haarRep p
  let U := (r67C_U0 p).potential
  let A : TreeN → OmegaHaarNamedEnergyCompletion p :=
    fun n => omegaHaarCompletion_scale p (f n) A0
  have hpin : ∀ n, omegaHaarNamedEnergyCompletion_pinned p (A n) =
      omegaPinnedRealScale (f n) (r67C_U0 p) := by
    intro n
    change omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_scale p (f n) A0) = _
    rw [omegaHaarCompletion_scale_pinned, hA0]
  -- the class sequence is energy-Cauchy with modulus ν
  have hC : OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) ν := by
    intro k n m hn hm F hF
    change omegaRealEnergyOn (fun v =>
        (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p (A m)).potential v) F ≤ TreeR.ofQ (eps k)
    rw [hpin n, hpin m]
    have hfun : (fun v => (omegaPinnedRealScale (f n) (r67C_U0 p)).potential v +
        -(omegaPinnedRealScale (f m) (r67C_U0 p)).potential v) =
        omegaRealScale (f n + -f m) U := by
      funext v
      exact r67C_id1 (f n) (f m) (U v)
    rw [hfun, omegaRealEnergyOn_scale]
    have h1 : f n + -f m ≤ TreeR.ofQ (eps k) := by
      have h := hf k n m hn hm
      rw [TreeR.le_def] at h ⊢
      rw [← r67C_id6 (f n) (TreeR.ofQ (eps k)) (f m)]
      exact h
    have h2 : -(f n + -f m) ≤ TreeR.ofQ (eps k) := by
      have h := hf k m n hm hn
      rw [TreeR.le_def] at h ⊢
      rw [← r67C_id5 (f n) (TreeR.ofQ (eps k)) (f m)]
      exact h
    have hsq := r67C_sq_le_of_abs_le _ _ h1 h2
    have hE := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (f n + -f m))
      (r67C_U0_energy_le p F hF)
    rw [← TreeR.one_def, CSR.mul_one] at hE
    apply TreeR.le_trans hE (TreeR.le_trans hsq _)
    rw [← TreeR.ofQ_mul]
    exact TreeR.ofQ_le_ofQ (epsq_le_eps k)
  obtain ⟨L, hL⟩ := H A ν hC
  let c := omegaRealEdgeDrop (L).potential r67C_edge
  refine ⟨c, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hL (k + k)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn [r67C_edge] (r67C_nodup_single r67C_edge)
  change omegaRealEnergyOn (fun v =>
      (L).potential v +
      -(omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v) [r67C_edge] ≤
      TreeR.ofQ (eps (k + k)) at h
  rw [hpin n] at h
  change omegaRealEdgeCost (fun v =>
      (L).potential v +
      -(f n * U v)) r67C_edge + 𝟘 ≤ TreeR.ofQ (eps (k + k)) at h
  rw [add_zero] at h
  unfold omegaRealEdgeCost at h
  have hd : omegaRealEdgeDrop (fun v =>
      (L).potential v + -(f n * U v)) r67C_edge =
      c + -f n := by
    unfold omegaRealEdgeDrop
    rw [r67C_id4]
    have hu := r67C_U0_drop p r67C_edge
    unfold omegaRealEdgeDrop at hu
    change _ + -(f n * (U r67C_edge.1 + -U (omegaStep TreeN.zero r67C_edge.1 r67C_edge.2))) = _
    rw [hu]
    change _ + -(f n * TreeR.ofQ (pt r67C_edge r67C_edge)) = _
    rw [pt_self, ← TreeR.one_def, CSR.mul_one]
    rfl
  rw [hd, eps_add, TreeR.ofQ_mul] at h
  have he : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps k) :=
    TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
  obtain ⟨hy1, hy2⟩ := r67C_abs_le_of_sq_le (c + -f n) (TreeR.ofQ (eps k)) he h
  constructor
  · rw [TreeR.le_def] at hy2 ⊢
    rw [r67C_id5 c (TreeR.ofQ (eps k)) (f n)]
    exact hy2
  · rw [TreeR.le_def] at hy1 ⊢
    rw [r67C_id6 c (TreeR.ofQ (eps k)) (f n)]
    exact hy1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r68D_unrestricted_of_pinnedStrongComplete
