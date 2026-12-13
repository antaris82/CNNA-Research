import Phase3_0035.LimitProbe
import Phase3_0035.EndEncoding



open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice

theorem p3akHostAUX_dist_self (X : OmegaHaarNamedEnergyCompletion o) : δ X X = 𝟘 := by
  unfold r73HaarSqDist
  rw [(omegaHaarCompletion_difference_zero_iff o X X).mpr rfl]
  exact (omegaHaarCompletion_energy_zero_iff o _).mpr (omegaHaarCompletion_zero_pinned o)


theorem p3akHostNEG_zero_probe :
    ¬ ∀ U : Ray Bool → Prop, p3aiLimitProbeOpen o b x ρ (p3hPairZero o b x ρ) U ↔
      (Ray.prefixTopology Bool).IsOpen U := by
  intro h
  have hU := (h (fun σ => σ TreeN.zero = true)).2 (p3ah_ray_coordinate_open TreeN.zero true)
  obtain ⟨k,hk⟩ := hU (fun _ => true) rfl
  have hc := hk (fun _ => false) (by
    rw [p3v_signed_zero,p3v_signed_zero,p3akHostAUX_dist_self]
    exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k))
  exact Bool.noConfusion hc


theorem p3akHostNEG_missing_block :
    ∃ σ τ : Ray Bool, δ (R (Jσ σ (u (ev TreeN.zero)))) (R (Jσ τ (u (ev TreeN.zero)))) = 𝟘 ∧
      ¬ Ray.Agree (TreeN.succ (TreeN.succ TreeN.zero)) σ τ := by
  let τ : Ray Bool := fun i => decide (i = TreeN.succ TreeN.zero)
  refine ⟨fun _ => false,τ,p3ah_unit_distance_zero o b x ρ _ _ TreeN.zero ?_,fun h => ?_⟩
  · change false = decide (TreeN.zero = TreeN.succ TreeN.zero)
    rw [decide_eq_false (fun he => TreeN.succ_ne_zero TreeN.zero he.symm)]
  · have hp := Ray.pointwise_of_agree h (TreeN.succ TreeN.zero) (TreeN.lt_succ_self _)
    change false = decide (TreeN.succ TreeN.zero = TreeN.succ TreeN.zero) at hp
    rw [decide_eq_true rfl] at hp
    exact Bool.noConfusion hp


theorem p3akHostNEG_no_uniform_threshold (A : V) :
    ¬ ∃ k : TreeN, ∀ (r : TreeN) (σ τ : Ray Bool),
      δ (R (Jσ σ A)) (R (Jσ τ A)) ≤ ofQ (eps (K := QStar) k) → Ray.Agree r σ τ := by
  intro ⟨k,hk⟩
  obtain ⟨r,hr⟩ := p3ah_single_probe_prefix o b x ρ A k
  let τ : Ray Bool := fun i => decide (i = r)
  have ha : Ray.Agree r (fun _ => false) τ := Ray.agree_of_pointwise (fun i hi => by
    change false = decide (i = r); rw [decide_eq_false (TreeN.ne_of_lt hi)])
  have hb := hk (TreeN.succ r) (fun _ => false) τ (hr _ _ ha)
  have hp := Ray.pointwise_of_agree hb r (TreeN.lt_succ_self r)
  change false = decide (r = r) at hp
  rw [decide_eq_true rfl] at hp
  exact Bool.noConfusion hp


theorem p3akHostPOS_prefix_zero (A : V) :
    ∀ σ τ : Ray Bool, δ (R (Jσ σ A)) (R (Jσ τ A)) ≤ ofQ (eps (K := QStar) TreeN.zero) →
      Ray.Agree TreeN.zero σ τ :=
  fun _ _ _ => Ray.agree_of_pointwise (fun i hi => False.elim (TreeN.not_lt_zero i hi))

end


theorem p3akHostPOS_zero_ray_in_image (base : OmegaNode TreeN.zero) :
    omegaForwardEndOf (⟨base,fun _ => TreeN.zero⟩ : OmegaForwardRay TreeN.zero) =
      p3aiBinaryEnd base (fun _ => false) := rfl


theorem p3akHostPOS_not_all_label (base : OmegaNode TreeN.zero) (l : TreeN)
    (h0 : l ≠ TreeN.zero) (h1 : l ≠ TreeN.one) :
    ∀ σ, p3aiBinaryEnd base σ ≠ omegaForwardEndOf (⟨base,fun _ => l⟩ : OmegaForwardRay TreeN.zero) := by
  intro σ h
  have he := omegaForwardCutEq_same_origin_labels base (p3aiBinaryLabels σ) (fun _ => l)
    ((omegaForwardEnd_eq_iff_cutEq _ _).1 h)
  have hz := congrArg (fun t : RayOmega => t TreeN.zero) he
  change p3aiBitLabel (σ TreeN.zero) = l at hz
  cases hs : σ TreeN.zero
  · rw [hs] at hz; exact h0 hz.symm
  · rw [hs] at hz; exact h1 hz.symm


theorem p3akHostPOS_end_child_base (base : OmegaNode TreeN.zero) (σ : Ray Bool) :
    p3aiBinaryEnd base σ =
      omegaForwardEndOf (⟨omegaStep TreeN.zero base (p3aiBitLabel (σ TreeN.zero)),
        p3aiBinaryLabels (fun k => σ (TreeN.succ k))⟩ : OmegaForwardRay TreeN.zero) := by
  have hl : p3aiBinaryLabels σ =
      omegaPrependLabel (p3aiBitLabel (σ TreeN.zero)) (p3aiBinaryLabels (fun k => σ (TreeN.succ k))) := by
    funext n
    cases n with
    | nil => rfl
    | cons c k => cases c; rfl
  unfold p3aiBinaryEnd
  rw [hl]
  exact (omegaForwardEnd_eq_iff _ _).2 (omegaPrepend_tailEq TreeN.zero base _ _)


theorem p3akHostNEG_image_depends_on_base (base : OmegaNode TreeN.zero) (σ : Ray Bool) :
    ∀ τ, p3aiBinaryEnd (omegaStep TreeN.zero base (TreeN.succ TreeN.one)) σ ≠ p3aiBinaryEnd base τ := by
  intro τ h
  have hs : p3aiBinaryEnd (omegaStep TreeN.zero base (TreeN.succ TreeN.one)) σ =
      omegaForwardEndOf (⟨base,omegaPrependLabel (TreeN.succ TreeN.one) (p3aiBinaryLabels σ)⟩ : OmegaForwardRay TreeN.zero) :=
    ((omegaForwardEnd_eq_iff _ _).2 (omegaPrepend_tailEq TreeN.zero base _ _)).symm
  rw [hs] at h
  have he := omegaForwardCutEq_same_origin_labels base _ (p3aiBinaryLabels τ)
    ((omegaForwardEnd_eq_iff_cutEq _ _).1 h)
  have hz := congrArg (fun t : RayOmega => t TreeN.zero) he
  change TreeN.succ TreeN.one = p3aiBitLabel (τ TreeN.zero) at hz
  exact p3ai_bit_label_ne_third (τ TreeN.zero) hz.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3akHostAUX_dist_self
#print axioms LocalStar.Rootless.p3akHostNEG_zero_probe
#print axioms LocalStar.Rootless.p3akHostNEG_missing_block
#print axioms LocalStar.Rootless.p3akHostNEG_no_uniform_threshold
#print axioms LocalStar.Rootless.p3akHostPOS_prefix_zero
#print axioms LocalStar.Rootless.p3akHostPOS_zero_ray_in_image
#print axioms LocalStar.Rootless.p3akHostPOS_not_all_label
#print axioms LocalStar.Rootless.p3akHostPOS_end_child_base
#print axioms LocalStar.Rootless.p3akHostNEG_image_depends_on_base

namespace LocalStar.Rootless
open Energy FTree Ground
section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "M" => p3iPairMask o b x ρ
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "d" => (fun i => ofQ (p3fIncrementQ b (x::ρ) i))


theorem p3akHostPOS_gap_four (A : V) (hA : R A = L) (σ τ : Ray Bool) (i : TreeN) (hi : σ i ≠ τ i) :
    (omegaRealTwo*omegaRealTwo)*d (ev i) ≤ δ (R (Jσ σ A)) (R (Jσ τ A)) := by
  let B := M (p3yDifferenceMask σ τ) A
  have hb : c B (ev i) = c A (ev i) := by
    unfold B
    rw [p3i_pair_mask_coeff]
    have he : p3yDifferenceMask σ τ (ev i) = true := by
      unfold p3yDifferenceMask
      rw [p3g_address_even]
      change (!(σ i == τ i)) = true
      cases hs : σ i <;> cases ht : τ i
      · exact False.elim (hi (hs.trans ht.symm))
      · rfl
      · rfl
      · exact False.elim (hi (hs.trans ht.symm))
    rw [he] <;> rfl
  have h := p3ai_coefficient_square_bound o b x ρ B (ev i)
  rw [hb,p3ai_limit_coeff_square o b x ρ A hA] at h
  rw [p3y_signed_distance_exact]
  exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3akHostPOS_gap_four

namespace LocalStar.Rootless
open Energy FTree Ground
section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "ev" => p3gTwice
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "d" => (fun i => ofQ (p3fIncrementQ b (x::ρ) i))


theorem p3akHostNEG_subtype_without_optimality :
    ∃ T : V → V, (∀ A B, E (T A) B = -E A (T B)) ∧ (∀ A, E (T A) (T A) ≤ E A A) ∧
      ∀ σ : Ray Bool, T ≠ Jσ σ := by
  refine ⟨p3adOrientationPath o b x ρ (fun _ => false) (fun _ => true) 𝟘,
    p3ad_path_skew o b x ρ _ _ 𝟘, fun A => by rw [p3ad_path_pair]; exact TreeR.le_refl _, ?_⟩
  intro σ h
  have hO : p3tCofinalOptimal o b x ρ (p3adOrientationPath o b x ρ (fun _ => false) (fun _ => true) 𝟘) := by
    rw [h]; exact p3v_signed_cofinal o b x ρ σ
  have h₁ : (𝟘 : TreeR QStar) ≠ 𝟙 := TreeR.zero_ne_one
  have h₂ : (𝟘 : TreeR QStar) ≠ -𝟙 := by
    intro hz
    have hn := congrArg (fun r : TreeR QStar => -r) hz
    change -(𝟘 : TreeR QStar) = - -𝟙 at hn
    rw [neg_zero,neg_neg] at hn
    exact h₁ hn
  have he := (p3ae_path_optimal_iff_equal o b x ρ _ _ 𝟘 h₁ h₂).1 hO
  exact Bool.noConfusion (congrFun he TreeN.zero)


theorem p3akHostNEG_gap_without_difference :
    ¬ ∀ (A : V), R A = L → ∀ (σ τ : Ray Bool) (i : TreeN), d (ev i) ≤ δ (R (Jσ σ A)) (R (Jσ τ A)) := by
  intro h
  obtain ⟨A,hA⟩ := p3j_limit_in_pair_image o b x ρ
  have hh := h A hA (fun _ => false) (fun _ => false) TreeN.zero
  rw [p3akHostAUX_dist_self] at hh
  exact TreeR.not_lt_of_le hh (TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ (ev TreeN.zero)))


theorem p3akHostNEG_gap_zero_vector :
    ¬ ∀ (A : V) (σ τ : Ray Bool) (i : TreeN), σ i ≠ τ i → d (ev i) ≤ δ (R (Jσ σ A)) (R (Jσ τ A)) := by
  intro h
  have hh := h (p3hPairZero o b x ρ) (fun _ => false) (fun _ => true) TreeN.zero Bool.noConfusion
  rw [p3v_signed_zero,p3v_signed_zero,p3akHostAUX_dist_self] at hh
  exact TreeR.not_lt_of_le hh (TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ (ev TreeN.zero)))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3akHostNEG_subtype_without_optimality
#print axioms LocalStar.Rootless.p3akHostNEG_gap_without_difference
#print axioms LocalStar.Rootless.p3akHostNEG_gap_zero_vector
