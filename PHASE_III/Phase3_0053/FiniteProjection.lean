import Phase3_0053.EdgeDomination
import ConsolidatedR61.HaarCauchySchwarz
import Phase3_0012.ComponentExtension

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "D" => omegaHaarCompletion_difference o

theorem p3bc_sum_edge_weight (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ K : QStar, 𝟘 ≤ K ∧ ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
      SComplex.sumRL F (fun e => r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e) ≤ TreeR.ofQ K * d n := by
  induction F with
  | nil =>
    refine ⟨𝟘,TOField.le_refl _,TreeN.zero,?_⟩
    intro n _
    change (𝟘 : TreeR QStar) ≤ TreeR.ofQ 𝟘 * d n
    rw [TreeR.ofQ_zero,zero_mul]
    exact TreeR.le_refl _
  | cons e F ih =>
    obtain ⟨K0,hK0,N0,h0⟩ := p3bc_edge_weight_exists o b x ρ e
    obtain ⟨K1,hK1,N1,h1⟩ := ih
    have hp := TOField.add_le_add hK0 hK1
    rw [zero_add] at hp
    refine ⟨K0+K1,hp,TreeN.maxN N0 N1,?_⟩
    intro n hn
    change r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e +
      SComplex.sumRL F (fun f => r164EdgeCoord o (U n) f*r164EdgeCoord o (U n) f) ≤ _
    rw [TreeR.ofQ_add,right_distrib]
    exact TreeR.add_le_add (h0 n (TreeN.le_of_maxN_le_left hn)) (h1 n (TreeN.le_of_maxN_le_right hn))

theorem p3bc_finite_weight_bound (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (X : H) (hX : r178FiniteSupported o F X) :
    ∃ K : QStar, 𝟘 ≤ K ∧ ∃ N : TreeN, ∀ n, TreeN.PathLE N n → E (U n) X*E (U n) X ≤ TreeR.ofQ K*d n := by
  obtain ⟨K,hK,N,hN⟩ := p3bc_sum_edge_weight o b x ρ F
  let f := r164EdgeCoord o X
  let M := SComplex.sumRL F (fun e => f e*f e)
  obtain ⟨m,hm⟩ := TreeR.archimedean M
  have hm' : M ≤ TreeR.ofQ (natCast m : QStar) := TreeR.le_of_lt hm
  have hM : 𝟘 ≤ M := SComplex.sumRL_nonneg F (fun e _ => omegaReal_square_nonneg (f e))
  have hfix := (r164EdgeProjection_fixed_iff o F hF X).mpr hX
  refine ⟨natCast m*K,TOField.mul_nonneg (TOField.natCast_nonneg m) hK,N,?_⟩
  intro n hn
  let g := r164EdgeCoord o (U n)
  have he : E (U n) X = SComplex.sumRL F (fun e => f e*g e) := by
    have h := r164EdgeSum_pair_right o F f (U n)
    change E (U n) (r164EdgeProjection o F X) = _ at h
    rw [hfix] at h
    exact h
  rw [he]
  apply TreeR.le_trans (r61C_sumRL_cauchySchwarz f g F)
  change M*SComplex.sumRL F (fun e => g e*g e) ≤ _
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hM (hN n hn))
  have hz : (𝟘 : TreeR QStar) ≤ TreeR.ofQ K*d n := by
    change (𝟘 : TreeR QStar) ≤ TreeR.ofQ K * TreeR.ofQ (p3fIncrementQ b (x::ρ) n)
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.mul_nonneg hK (TOField.le_of_lt (p3f_incrementQ_pos b x ρ n)))
  have h := TreeR.mul_le_mul_of_nonneg_left hz hm'
  rw [mul_comm (TreeR.ofQ K*d n) M,mul_comm (TreeR.ofQ K*d n) (TreeR.ofQ (natCast m : QStar)),← mul_assoc (TreeR.ofQ (natCast m : QStar)) (TreeR.ofQ K) (d n),← TreeR.ofQ_mul] at h
  exact h

theorem p3bc_finite_component (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (X : H) (hX : r178FiniteSupported o F X) : ∃ A : V, p3lComponent o b x ρ X A := by
  obtain ⟨K,hK,N,hN⟩ := p3bc_finite_weight_bound o b x ρ F hF X hX
  exact p3bb_projection_of_weight_bound o b x ρ X K hK N hN

theorem p3bc_rotation_component (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (A B : H) (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B) (q : r173RotationCoord) (X : V) :
    ∃ Y : V, p3lComponent o b x ρ (r174AmbientRotation o A B q (R X)) Y := by
  let T := r174AmbientRotation o A B q (R X)
  obtain ⟨Z,hZ⟩ := p3bc_finite_component o b x ρ F hF (D T (R X))
    (p3bb_ambient_rotation_difference_support o F A B (R X) ha hb q)
  refine ⟨p3hPairAdd o b x ρ X Z,?_⟩
  have h := p3l_component_add o b x ρ (R X) (D T (R X)) X Z (p3l_component_realized o b x ρ X) hZ
  have he : omegaHaarCompletion_add o (R X) (D T (R X)) = T := by
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]
  rw [he] at h
  exact h

theorem p3bc_rotation_energy_iff_fixed (F : List (OmegaOrientedEdge TreeN.zero))
    (A B : H) (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B)
    (hf : r170OrthonormalFrame o A B) (q : r173RotationCoord) (hq : r173RotationUnit q)
    (X Y : V) (hy : p3lComponent o b x ρ (r174AmbientRotation o A B q (R X)) Y) :
    E (R Y) (R Y) = E (R X) (R X) ↔ r174AmbientRotation o A B q (R X) = R X := by
  let T := r174AmbientRotation o A B q (R X)
  have hp := p3bb_projection_energy_split o b x ρ T Y hy
  have hi : E T T = E (R X) (R X) := r174AmbientRotation_pair o A B (R X) (R X) hf q hq
  constructor
  · intro h
    rw [hi,h] at hp
    have hz : E (D T (R Y)) (D T (R Y)) = 𝟘 := by
      have hh := congrArg (fun z : TreeR QStar => -E (R X) (R X) + z) hp
      rw [neg_add_cancel,← add_assoc,neg_add_cancel,zero_add] at hh
      exact hh.symm
    have hzero := (omegaHaarCompletion_pair_definite o _).mp hz
    have he := (omegaHaarCompletion_difference_zero_iff o T (R Y)).mp hzero
    apply (p3bb_ambient_rotation_realized_iff_fixed o b x ρ F A B ha hb q X).mp
    exact (p3h_pair_realize_image o b x ρ T).mp ⟨Y,he.symm⟩
  · intro h
    change T = R X at h
    have hY := p3l_component_realized o b x ρ X
    have h' : p3lComponent o b x ρ (R X) Y := by rw [← h]; exact hy
    have he := p3j_component_unique o b x ρ (R X) Y X h' hY
    rw [he]

theorem p3bc_rotation_exists_energy_iff_fixed (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (A B : H) (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B)
    (hf : r170OrthonormalFrame o A B) (q : r173RotationCoord) (hq : r173RotationUnit q) (X : V) :
    ∃ Y : V, p3lComponent o b x ρ (r174AmbientRotation o A B q (R X)) Y ∧
      (E (R Y) (R Y) = E (R X) (R X) ↔ r174AmbientRotation o A B q (R X) = R X) := by
  obtain ⟨Y,hy⟩ := p3bc_rotation_component o b x ρ F hF A B ha hb q X
  exact ⟨Y,hy,p3bc_rotation_energy_iff_fixed o b x ρ F A B ha hb hf q hq X Y hy⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bc_sum_edge_weight
#print axioms LocalStar.Rootless.p3bc_finite_weight_bound
#print axioms LocalStar.Rootless.p3bc_finite_component
#print axioms LocalStar.Rootless.p3bc_rotation_component
#print axioms LocalStar.Rootless.p3bc_rotation_energy_iff_fixed

#print axioms LocalStar.Rootless.p3bc_rotation_exists_energy_iff_fixed
