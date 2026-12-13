import Phase3_0054.NamedFiniteBudget

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3bd_tail_succ (c : TreeN → TreeR QStar) (n m : TreeN) :
    p3gSquareSum c (TreeN.succ m) + -p3gSquareSum c n =
      c m*c m + (p3gSquareSum c m + -p3gSquareSum c n) := by
  change (c m*c m + p3gSquareSum c m) + -p3gSquareSum c n = _
  rw [add_assoc]

theorem p3bd_tail_add_bound (f g : TreeN → TreeR QStar) (n m : TreeN) (hm : TreeN.PathLE n m) :
    p3gSquareSum (fun i => f i+g i) m + -p3gSquareSum (fun i => f i+g i) n ≤
      omegaRealTwo*(p3gSquareSum f m + -p3gSquareSum f n) +
      omegaRealTwo*(p3gSquareSum g m + -p3gSquareSum g n) := by
  obtain ⟨j,rfl⟩ := TreeN.exists_of_le hm; clear hm
  induction j with
  | nil =>
    rw [show ([] : TreeN) = TreeN.zero from rfl,TreeN.add_zero,add_neg_cancel,add_neg_cancel,add_neg_cancel,mul_zero,add_zero]
    exact TreeR.le_refl _
  | cons u j ih =>
    cases u
    rw [show (UnitChild.only :: j : TreeN) = TreeN.succ j from rfl]
    rw [TreeN.add_succ,p3bd_tail_succ (fun i => f i+g i) n (n+j),
      p3bd_tail_succ f n (n+j),p3bd_tail_succ g n (n+j)]
    rw [left_distrib omegaRealTwo (f (n+j)*f (n+j)),
      left_distrib omegaRealTwo (g (n+j)*g (n+j)),
      add_add_add_comm (omegaRealTwo*(f (n+j)*f (n+j)))]
    exact TreeR.add_le_add (omegaReal_square_triangle (f (n+j)) (g (n+j))) ih

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "D" => omegaHaarCompletion_difference o
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => (fun X : H => fun i => E (U i) X)
local notation "B" => p3bdListBudget o b x ρ

theorem p3bd_bessel_tail (X : H) (n m : TreeN) :
    p3gSquareSum (c X) m + -p3gSquareSum (c X) n ≤ E X X := by
  have h := p3g_bessel o b x ρ (p3gPrefix m) (p3g_prefix_nodup m) X
  have hn : (𝟘 : TreeR QStar) ≤ p3gSquareSum (c X) n :=
    SComplex.sumRL_nonneg (p3gPrefix n) (fun i _ => omegaReal_square_nonneg (E (U i) X))
  have hz := TreeR.add_le_add_left (-p3gSquareSum (c X) n) hn
  rw [add_zero,neg_add_cancel] at hz
  have hh := TreeR.add_le_add h hz
  rw [add_zero] at hh
  exact hh

def p3bdNamedModulus (X : OmegaHaarNamedEnergyCauchy o) (k : TreeN) : TreeN :=
  let j := TreeN.succ (TreeN.succ k)
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let K := p3bdNameBound o X * (B F).1
  TreeN.maxN (B F).2 (TOField.archBound ((K*(p3bArityCoefficient b (Word.depth (x::ρ))*r249NormSq b (Word.depth (x::ρ)))) * inv (eps (K := QStar) j)))

theorem p3bd_named_square_tail (X : OmegaHaarNamedEnergyCauchy o) :
    p3gSquareTail (c (omegaHaarNamedEnergy_class o X)) (p3bdNamedModulus o b x ρ X) := by
  intro k n m hn hm
  let j := TreeN.succ (TreeN.succ k)
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let A := omegaHaarNamedEnergy_class o X
  let Y := r164EdgeProjection o F A
  let Z := D A Y
  let M := p3bdNameBound o X
  let K := M * (B F).1
  have hF : NodupL F := (omegaHaarNamedEnergyLimit_truncation o X).nodup j
  have hY : r178FiniteSupported o F Y := p3bc_edge_projection_support o F hF A
  have hYbound : E Y Y ≤ TreeR.ofQ M := by
    apply TreeR.le_trans _ (p3bd_name_bound o X)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact p3b_projection_contraction o (r164EdgeProjection o F) (r164EdgeProjection_selfAdjoint o F) (r164EdgeProjection_idem o F hF) A
  have hK : 𝟘 ≤ K := TOField.mul_nonneg (p3bd_name_bound_nonneg o X) (p3bd_list_budget o b x ρ F).1
  have htail := p3bb_weighted_square_modulus o b x ρ (c Y) K hK (B F).2
    (p3bd_finite_budget_bound o b x ρ F hF Y hY M hYbound)
  have hy : p3gSquareSum (c Y) m + -p3gSquareSum (c Y) n ≤ TreeR.ofQ (eps (K := QStar) j) :=
    htail j n m hn hm
  have hZ : E Z Z ≤ TreeR.ofQ (eps (K := QStar) j) := by
    rw [omegaHaarCompletion_pair_self]
    change r73HaarSqDist o A Y ≤ _
    apply TreeR.le_trans (p3bc_named_density o X j)
    exact TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_add j j) (TreeN.le_succ (j+j))))
  have hz : p3gSquareSum (c Z) m + -p3gSquareSum (c Z) n ≤ TreeR.ofQ (eps (K := QStar) j) :=
    TreeR.le_trans (p3bd_bessel_tail o b x ρ Z n m) hZ
  have he : c A = (fun i => c Y i+c Z i) := by
    funext i
    change E (U i) A = E (U i) Y + E (U i) (D A Y)
    rw [omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]
  change p3gSquareSum (c A) m + -p3gSquareSum (c A) n ≤ _
  rw [he]
  apply TreeR.le_trans (p3bd_tail_add_bound (c Y) (c Z) n m hm)
  rw [← omegaRealFourEps_shift k]
  have htwo := omegaRealTwo_nonneg
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left htwo hy) (TreeR.mul_le_mul_of_nonneg_left htwo hz)

theorem p3bd_global_square_tail (X : H) : ∃ μ : TreeN → TreeN, p3gSquareTail (c X) μ := by
  induction X using Quotient.ind with
  | _ A => exact ⟨p3bdNamedModulus o b x ρ A,p3bd_named_square_tail o b x ρ A⟩

theorem p3bd_global_component (X : H) : ∃ A : V, p3lComponent o b x ρ X A := by
  obtain ⟨μ,hμ⟩ := p3bd_global_square_tail o b x ρ X
  exact p3ba_projection_coefficients o b x ρ X μ hμ

theorem p3bd_global_decomposition (X : H) : ∃ A : V, ∃ Z : H,
    X = omegaHaarCompletion_add o (R A) Z ∧ (∀ Q : V, E Z (R Q) = 𝟘) ∧
      E X X = E (R A) (R A)+E Z Z := by
  obtain ⟨A,hA⟩ := p3bd_global_component o b x ρ X
  refine ⟨A,D X (R A),?_,p3ba_projection_residual o b x ρ X A hA,p3bb_projection_energy_split o b x ρ X A hA⟩
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]

theorem p3bd_global_component_unique (X : H) : ∃ A : V, p3lComponent o b x ρ X A ∧
    ∀ Q : V, p3lComponent o b x ρ X Q → Q = A := by
  obtain ⟨A,hA⟩ := p3bd_global_component o b x ρ X
  exact ⟨A,hA,fun Q hQ => p3j_component_unique o b x ρ X Q A hQ hA⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bd_tail_add_bound
#print axioms LocalStar.Rootless.p3bd_bessel_tail
#print axioms LocalStar.Rootless.p3bdNamedModulus
#print axioms LocalStar.Rootless.p3bd_named_square_tail
#print axioms LocalStar.Rootless.p3bd_global_square_tail
#print axioms LocalStar.Rootless.p3bd_global_component
#print axioms LocalStar.Rootless.p3bd_global_decomposition
#print axioms LocalStar.Rootless.p3bd_global_component_unique
