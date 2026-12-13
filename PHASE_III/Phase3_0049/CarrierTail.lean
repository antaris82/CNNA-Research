import Phase3_0048.EdgeCarrierBridge
import Phase3_0010.LimitInSpan
import Phase3_0009.ProjectionLimits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)

theorem p3ay_omission_down (n m : TreeN) (hn : TreeN.PathLE n m) (e : OmegaOrientedEdge TreeN.zero)
    (he : r185OmitRegion e (r249Deep o b (b+m) (x::ρ))) :
    r185OmitRegion e (r249Deep o b (b+n) (x::ρ)) :=
  r185OmitRegion_down e _ _ (p3_same_path_anchor_nested o b _ _ (x::ρ) (TreeN.add_le_add_left b hn)) he

theorem p3ay_unit_omission_upper (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : r185OmitRegion e (r249Deep o b (b+TreeN.succ n) (x::ρ))) : r164EdgeCoord o (U n) e = 𝟘 :=
  p3ax_unit_edge_omitted o b x ρ n e (p3ay_omission_down o b x ρ n (TreeN.succ n) (TreeN.le_succ n) e he) he

theorem p3ay_increment_not_finite_supported (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) :
    ¬ r178FiniteSupported o F (p3bPathIncrement o b (x::ρ) n) := by
  intro hF
  apply p3ax_unit_not_finite_supported o b x ρ n F
  intro e he
  unfold r164EdgeCoord p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left]
  have hz := hF e he
  unfold r164EdgeCoord at hz
  rw [hz,mul_zero]

theorem p3ay_probe_agreement (Z W : R174Vector o) (hp : ∀ i, E Z (U i) = E W (U i)) (A : H) :
    E Z (R A) = E W (R A) := by
  have hz := p3ax_pair_orthogonal_of_units o b x ρ (omegaHaarCompletion_difference o Z W) (by
    intro i
    rw [omegaHaarCompletion_pair_difference_left,hp i,add_neg_cancel]) A
  rw [omegaHaarCompletion_pair_difference_left] at hz
  have hh := congrArg (fun r : TreeR QStar => r + E W (R A)) hz
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
  exact hh

theorem p3ay_two_probe_read (Z : R174Vector o) (n m : TreeN) (hnm : n ≠ m)
    (hp : ∀ i, i ≠ n → i ≠ m → E Z (U i) = 𝟘) (A : H) :
    E Z (R A) = E Z (U n) * E (U n) (R A) + E Z (U m) * E (U m) (R A) := by
  let W := omegaHaarCompletion_add o (omegaHaarCompletion_scale o (E Z (U n)) (U n))
    (omegaHaarCompletion_scale o (E Z (U m)) (U m))
  have hh : ∀ i, E Z (U i) = E W (U i) := by
    intro i
    unfold W
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]
    by_cases hn : i = n
    · subst i
      rw [p3f_unit_increment_self o b x ρ n,p3f_unit_increment_pair_distinct o b (x::ρ) m n (Ne.symm hnm),mul_one,mul_zero,add_zero]
    · by_cases hm : i = m
      · subst i
        rw [p3f_unit_increment_pair_distinct o b (x::ρ) n m hnm,p3f_unit_increment_self o b x ρ m,mul_zero,mul_one,zero_add]
      · rw [hp i hn hm,p3f_unit_increment_pair_distinct o b (x::ρ) n i (Ne.symm hn),
          p3f_unit_increment_pair_distinct o b (x::ρ) m i (Ne.symm hm),mul_zero,mul_zero,zero_add]
  rw [p3ay_probe_agreement o b x ρ Z W hh A]
  unfold W
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]

theorem p3ay_realized_fixed_finite_zero (A : H) (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero))
    (hs : r178FiniteSupported o F (R A)) (hf : p3dProjector o b (x::ρ) n (R A) = R A) :
    R A = omegaHaarCompletion_zero o :=
  r178Sector_finite_fixed_zero o (r249Deep o b (b+n) (x::ρ)) F (R A) hs hf

theorem p3ay_tail_reduction (A L : H) (n : TreeN) (c : TreeR QStar)
    (ht : ∀ i, TreeN.PathLE n i → p3iPairCoefficient o b x ρ A i = c * p3iPairCoefficient o b x ρ L i) :
    R A = omegaHaarCompletion_add o
      (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) (R A))
      (omegaHaarCompletion_scale o c (omegaHaarCompletion_difference o (R L)
        (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) (R L)))) := by
  let C := p3hPairAdd o b x ρ (p3iPairMask o b x ρ (p3iCutMask n) A)
    (p3hPairScale o b x ρ c (p3iPairMask o b x ρ (fun i => !(p3iCutMask n i)) L))
  have he : A = C := by
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change E (U i) (R A) = E (U i) (R C)
    unfold C
    rw [p3h_pair_realize_add,p3h_pair_realize_scale,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    change p3iPairCoefficient o b x ρ A i =
      p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ (p3iCutMask n) A) i +
        c * p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ (fun j => !(p3iCutMask n j)) L) i
    rw [p3i_pair_mask_coeff,p3i_pair_mask_coeff]
    rcases TreeN.le_or_lt n i with hn | hi
    · have hnot : ¬ TreeN.PathLT i n := fun h => TreeN.lt_irrefl i (TreeN.lt_of_lt_of_le h hn)
      have hb : p3iCutMask n i = false := decide_eq_false hnot
      rw [hb]
      change p3iPairCoefficient o b x ρ A i = 𝟘 + c * p3iPairCoefficient o b x ρ L i
      rw [zero_add]
      exact ht i hn
    · have hb : p3iCutMask n i = true := decide_eq_true hi
      rw [hb]
      change p3iPairCoefficient o b x ρ A i = p3iPairCoefficient o b x ρ A i + c * 𝟘
      rw [mul_zero,add_zero]
  have hm : R (p3iPairMask o b x ρ (fun i => !(p3iCutMask n i)) L) =
      omegaHaarCompletion_difference o (R L) (R (p3iPairMask o b x ρ (p3iCutMask n) L)) := by
    have hl : L = p3hPairAdd o b x ρ (p3iPairMask o b x ρ (p3iCutMask n) L)
        (p3iPairMask o b x ρ (fun i => !(p3iCutMask n i)) L) := by
      apply p3h_pair_coefficient_ext o b x ρ
      intro i
      rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_right]
      change p3iPairCoefficient o b x ρ L i = p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ (p3iCutMask n) L) i +
        p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ (fun j => !(p3iCutMask n j)) L) i
      rw [p3i_pair_mask_coeff,p3i_pair_mask_coeff]
      cases p3iCutMask n i with
      | false => exact (zero_add _).symm
      | true => exact (add_zero _).symm
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right]
    have hp := congrArg (fun X => E Z (R X)) hl
    rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_right] at hp
    rw [hp,add_right_comm,add_neg_cancel,zero_add]
  calc
    R A = R C := congrArg R he
    _ = _ := by
      unfold C
      rw [p3h_pair_realize_add,p3h_pair_realize_scale,hm,p3i_pair_mask_realizes_projection,p3i_pair_mask_realizes_projection]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ay_omission_down
#print axioms LocalStar.Rootless.p3ay_unit_omission_upper
#print axioms LocalStar.Rootless.p3ay_increment_not_finite_supported
#print axioms LocalStar.Rootless.p3ay_probe_agreement
#print axioms LocalStar.Rootless.p3ay_two_probe_read
#print axioms LocalStar.Rootless.p3ay_realized_fixed_finite_zero
#print axioms LocalStar.Rootless.p3ay_tail_reduction
