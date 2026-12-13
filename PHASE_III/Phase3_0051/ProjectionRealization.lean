import Phase3_0051.FiniteCarrier
import Phase3_0020.EnergyRigidity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)

theorem p3ba_finite_image_zero (X : R174Vector o) (F : List (OmegaOrientedEdge TreeN.zero))
    (hf : r178FiniteSupported o F X) (hX : p3hRealized o b x ρ X) : X = omegaHaarCompletion_zero o := by
  obtain ⟨A,hA⟩ := (p3h_pair_realize_image o b x ρ X).mpr hX
  rw [← hA] at hf ⊢
  exact p3ba_realized_finite_zero o b x ρ F A hf

theorem p3ba_projection_coefficients (X : R174Vector o) (μ : TreeN → TreeN)
    (h : p3gSquareTail (fun i => E (U i) X) μ) :
    ∃ A : H, ∀ i, E (U i) (R A) = E (U i) X := by
  obtain ⟨c,hc⟩ := p3g_coefficient_names_exist o b (x::ρ) X
  let S : P3gStreams := ⟨fun n => c (p3gTwice n),fun n => c (TreeN.succ (p3gTwice n))⟩
  have he : ∀ i, p3gStreamCoeff S i = E (U i) X := by
    intro i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even]
      exact hc _
    · rw [p3g_stream_odd]
      exact hc _
  let D : P3gBlockData := ⟨S,μ,by
    intro k n m hn hm
    rw [show p3gStreamCoeff S = (fun i => E (U i) X) from funext he]
    exact h k (p3gTwice n) (p3gTwice m) (TreeN.le_trans hn (p3g_le_twice n)) (p3g_twice_mono n m hm)⟩
  refine ⟨p3hPairClass o b x ρ D,?_⟩
  intro i
  change E (U i) (p3gBlockLimit o b x ρ D) = _
  rw [p3g_block_limit_coefficient]
  exact he i

theorem p3ba_projection_residual (X : R174Vector o) (A : H) (h : ∀ i, E (U i) (R A) = E (U i) X) (B : H) :
    E (omegaHaarCompletion_difference o X (R A)) (R B) = 𝟘 := by
  apply p3ax_pair_orthogonal_of_units o b x ρ _ _ B
  intro i
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm o X (U i),
    omegaHaarCompletion_pair_comm o (R A) (U i),h i,add_neg_cancel]

theorem p3ba_projection_unique (X : R174Vector o) (A B : H)
    (ha : ∀ i, E (U i) (R A) = E (U i) X) (hb : ∀ i, E (U i) (R B) = E (U i) X) : A = B := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  exact (ha i).trans (hb i).symm

theorem p3ba_projection_parseval (X : R174Vector o) (A : H)
    (h : ∀ i, E (U i) (R A) = E (U i) X) :
    TreeR.ConvergesTo (fun n => p3gSquareSum (fun i => E (U i) X) (p3gTwice n)) (E (R A) (R A)) := by
  have he : (fun i => E (U i) X) = p3iPairCoefficient o b x ρ A := funext (fun i => (h i).symm)
  rw [he]
  exact p3t_even_square_limit o b x ρ A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ba_finite_image_zero
#print axioms LocalStar.Rootless.p3ba_projection_coefficients
#print axioms LocalStar.Rootless.p3ba_projection_residual
#print axioms LocalStar.Rootless.p3ba_projection_unique
#print axioms LocalStar.Rootless.p3ba_projection_parseval
