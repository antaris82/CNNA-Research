import Phase3_0033.PrefixChart
import Phase3_0025.SignGeometry
import Phase3_0031.DiscretePaths

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3ah_prefix_agreement_iff (σ τ : Ray Bool) (r : TreeN) :
    p3yPrefixAgreement σ τ r ↔ Ray.Agree r σ τ := by
  constructor
  · intro h
    apply Ray.agree_of_pointwise
    intro i hi
    exact h i ((p3y_twice_lt_iff i r).2 hi)
  · intro h i hi
    exact Ray.pointwise_of_agree h i ((p3y_twice_lt_iff i r).1 hi)

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "δ" => r73HaarSqDist o
local notation "P" => (fun r => p3iPairMask o b x ρ (p3iCutMask (ev r)))

theorem p3ah_unit_distance_zero (σ τ : Ray Bool) (i : TreeN) (h : σ i = τ i) :
    δ (R (T σ (u (ev i)))) (R (T τ (u (ev i)))) = 𝟘 := by
  rw [p3v_signed_forward,p3v_signed_forward,h]
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_neg_cancel]
  exact (omegaHaarCompletion_energy_zero_iff o _).2 (omegaHaarCompletion_zero_pinned o)

theorem p3ah_agree_iff_unit_tests (σ τ : Ray Bool) (r : TreeN) :
    Ray.Agree r σ τ ↔ ∀ i, TreeN.PathLT i r →
      δ (R (T σ (u (ev i)))) (R (T τ (u (ev i)))) ≤ 𝟙 := by
  constructor
  · intro h i hi
    rw [p3ah_unit_distance_zero o b x ρ σ τ i (Ray.pointwise_of_agree h i hi)]
    exact TreeR.le_of_lt TreeR.zero_lt_one
  · intro h
    exact Ray.agree_of_pointwise (fun i hi => p3ae_signed_near_bit o b x ρ σ τ i (h i hi))

theorem p3ah_single_probe_prefix (A : V) (k : TreeN) :
    ∃ r : TreeN, ∀ σ τ : Ray Bool, Ray.Agree r σ τ →
      δ (R (T σ A)) (R (T τ A)) ≤ ofQ (eps (K := QStar) k) := by
  obtain ⟨r,hr⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (p3h_pair_prefix_converges o b x ρ A)
    (TreeN.succ (TreeN.succ k))
  have he := hr r (TreeN.le_refl r)
  simp only [← p3i_pair_mask_realizes_projection o b x ρ (ev r) A] at he
  refine ⟨r,fun σ τ h => ?_⟩
  apply TreeR.le_trans (p3y_prefix_distance_bound o b x ρ σ τ r ((p3ah_prefix_agreement_iff σ τ r).2 h) A)
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) he)
  rw [mul_assoc,omegaRealTwo_mul_eq_add (omegaRealTwo*TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k)))),omegaRealFourEps_shift] <;> exact TreeR.le_refl _

theorem p3ah_finite_probes_prefix (L : List V) (k : TreeN) :
    ∃ r : TreeN, ∀ σ τ : Ray Bool, Ray.Agree r σ τ → ∀ A, InL A L →
      δ (R (T σ A)) (R (T τ A)) ≤ ofQ (eps (K := QStar) k) := by
  induction L with
  | nil => exact ⟨TreeN.zero,fun _ _ _ _ h => h.elim⟩
  | cons A L ih =>
    obtain ⟨r,hr⟩ := p3ah_single_probe_prefix o b x ρ A k
    obtain ⟨s,hs⟩ := ih
    refine ⟨TreeN.maxN r s,fun σ τ h B hB => ?_⟩
    cases hB with
    | inl he =>
      rw [he]
      exact hr σ τ (Ray.agree_mono (TreeN.le_maxN_left r s) h)
    | inr hm => exact hs σ τ (Ray.agree_mono (TreeN.le_maxN_right r s) h) B hm

def p3ahSignedStrongOpen (U : Ray Bool → Prop) : Prop :=
  ∀ σ, U σ → ∃ (L : List V) (k : TreeN), ∀ τ : Ray Bool,
    (∀ A, InL A L → δ (R (T σ A)) (R (T τ A)) ≤ ofQ (eps (K := QStar) k)) → U τ

theorem p3ah_strong_open_iff_prefix (U : Ray Bool → Prop) :
    p3ahSignedStrongOpen o b x ρ U ↔ (Ray.prefixTopology Bool).IsOpen U := by
  constructor
  · intro h σ hσ
    obtain ⟨L,k,hL⟩ := h σ hσ
    obtain ⟨r,hr⟩ := p3ah_finite_probes_prefix o b x ρ L k
    exact ⟨r,fun τ ht => hL τ (hr σ τ (Ray.agree_symm ht))⟩
  · intro h σ hσ
    obtain ⟨r,hr⟩ := h σ hσ
    refine ⟨mapL (fun i => u (ev i)) (p3gPrefix r),TreeN.zero,fun τ ht => ?_⟩
    apply hr τ
    apply Ray.agree_symm
    apply (p3ah_agree_iff_unit_tests o b x ρ σ τ r).2
    intro i hi
    have he := ht (u (ev i)) (inL_mapL (fun j => u (ev j)) ((p3g_prefix_mem r i).2 hi))
    rw [eps_zero,TreeR.ofQ_one] at he
    exact he

def p3ahSignedTopology : Topology (Ray Bool) where
  IsOpen := p3ahSignedStrongOpen o b x ρ
  isOpen_univ := (p3ah_strong_open_iff_prefix o b x ρ _).2 (Ray.prefixTopology Bool).isOpen_univ
  isOpen_inter := fun U W hU hW => (p3ah_strong_open_iff_prefix o b x ρ _).2
    ((Ray.prefixTopology Bool).isOpen_inter U W ((p3ah_strong_open_iff_prefix o b x ρ U).1 hU)
      ((p3ah_strong_open_iff_prefix o b x ρ W).1 hW))
  isOpen_union := fun ι F hF => (p3ah_strong_open_iff_prefix o b x ρ _).2
    ((Ray.prefixTopology Bool).isOpen_union ι F (fun i => (p3ah_strong_open_iff_prefix o b x ρ _).1 (hF i)))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ah_prefix_agreement_iff
#print axioms LocalStar.Rootless.p3ah_unit_distance_zero
#print axioms LocalStar.Rootless.p3ah_agree_iff_unit_tests
#print axioms LocalStar.Rootless.p3ah_single_probe_prefix
#print axioms LocalStar.Rootless.p3ah_finite_probes_prefix
#print axioms LocalStar.Rootless.p3ahSignedStrongOpen
#print axioms LocalStar.Rootless.p3ah_strong_open_iff_prefix
#print axioms LocalStar.Rootless.p3ahSignedTopology
