import Phase3_0047.ResponseGeometryBridge
import Phase3_0060.DefectTransport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "Aₛ" => omegaHaarCompletion_scale o

private theorem p3bk_two_ne : omegaRealTwo ≠ 𝟘 := by
  intro hz
  have hh := r165Two_half
  rw [hz,zero_mul] at hh
  exact TreeR.zero_ne_one hh

theorem p3bk_defect_twist_operator (S T : H → H) (X Y : H) :
    p3bjDefectTwist o S T X Y = E X (Δ Y (Aₛ omegaRealTwo (p3bjDefect o S T Y))) := by
  unfold p3bjDefectTwist
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem p3bk_fixed_twist_iff_commute (S T F : H → H)
    (hf : ∀ X Y, E (F X) (F Y) = E X Y) (hs : Function.Surjective F) :
    (∀ X Y, p3bjDefectTwist o S T (F X) (F Y) = p3bjDefectTwist o S T X Y) ↔
    (∀ X, p3bjDefect o S T (F X) = F (p3bjDefect o S T X)) := by
  constructor
  · intro ht X
    apply omegaHaarCompletion_pair_ext o
    intro Y
    obtain ⟨W,rfl⟩ := hs Y
    have he := ht W X
    unfold p3bjDefectTwist at he
    rw [hf W X] at he
    have hn := CRing.add_left_cancel he
    have hm : omegaRealTwo * E (F W) (p3bjDefect o S T (F X)) = omegaRealTwo * E W (p3bjDefect o S T X) := by
      have hh := congrArg (fun z : TreeR QStar => -z) hn
      rw [neg_neg,neg_neg] at hh
      exact hh
    exact (TreeR.mul_left_cancel_of_ne p3bk_two_ne hm).trans (hf W (p3bjDefect o S T X)).symm
  · intro hc X Y
    unfold p3bjDefectTwist
    rw [hc Y,hf X Y,hf X (p3bjDefect o S T Y)]

end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "M" => p3auBalancedPair o b x ρ
local notation "W" => p3avContrastPlane o b x ρ
local notation "G" => p3avContrast o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ

private theorem p3bk_plane_pair (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s t v : TreeR QStar) :
    E (W σ (M i j) r s) (W σ (M i j) t v) = r*t+s*v := by
  obtain ⟨ht,hv⟩ := p3av_plane_read o b x ρ σ i j hs t v
  rw [p3m_pair_symm o b x ρ]
  change E (W σ (M i j) t v) (A₊ (Aₛ r (J (M i j))) (Aₛ s (T σ (M i j)))) = _
  rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,
    p3m_pair_symm o b x ρ (W σ (M i j) t v) (J (M i j)),
    p3m_pair_symm o b x ρ (W σ (M i j) t v) (T σ (M i j)),ht,hv]

theorem p3bk_contrast_rank_one_twist (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s t v : TreeR QStar) :
    G σ (M i j) (W σ (M i j) r s) (W σ (M i j) t v) =
      E (W σ (M i j) r s) (W σ (M i j) t v) +
      -(omegaRealTwo * (E (T σ (M i j)) (W σ (M i j) r s) * E (T σ (M i j)) (W σ (M i j) t v))) := by
  obtain ⟨_,hr⟩ := p3av_plane_read o b x ρ σ i j hs r s
  obtain ⟨_,ht⟩ := p3av_plane_read o b x ρ σ i j hs t v
  rw [p3av_plane_form o b x ρ σ i j hs,p3bk_plane_pair o b x ρ σ i j hs,hr,ht,
    omegaRealTwo_mul_eq_add,neg_add,add_assoc,← add_assoc (s*v) (-(s*v)) (-(s*v)),add_neg_cancel,zero_add]

theorem p3bk_contrast_ambient_rank_one_twist (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s t v : TreeR QStar) :
    G σ (M i j) (W σ (M i j) r s) (W σ (M i j) t v) =
      omegaHaarCompletion_pair o (R (W σ (M i j) r s))
        (omegaHaarCompletion_difference o (R (W σ (M i j) t v))
          (omegaHaarCompletion_scale o omegaRealTwo
            (r184Outer o (R (T σ (M i j))) (R (T σ (M i j))) (R (W σ (M i j) t v))))) := by
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  unfold r184Outer
  rw [omegaHaarCompletion_pair_scale_right]
  change G σ (M i j) (W σ (M i j) r s) (W σ (M i j) t v) =
    E (W σ (M i j) r s) (W σ (M i j) t v) +
    -(omegaRealTwo * (E (T σ (M i j)) (W σ (M i j) t v) * E (W σ (M i j) r s) (T σ (M i j))))
  rw [p3m_pair_symm o b x ρ (W σ (M i j) r s) (T σ (M i j)),
    mul_comm (E (T σ (M i j)) (W σ (M i j) t v))]
  exact p3bk_contrast_rank_one_twist o b x ρ σ i j hs r s t v

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bk_defect_twist_operator
#print axioms LocalStar.Rootless.p3bk_fixed_twist_iff_commute
#print axioms LocalStar.Rootless.p3bk_contrast_rank_one_twist
#print axioms LocalStar.Rootless.p3bk_contrast_ambient_rank_one_twist
