import Phase3_0006.NamedSeries

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3gEnergyName (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : CSeq QStar :=
  let D := omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p A).potential
    (omegaHaarNamedEnergyLimit_truncation p A)
  CSeq.ofRegular D.u D.isRegular_u

theorem p3g_energy_name_class (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    TreeR.mkR (p3gEnergyName p A) = omegaHaarCompletion_energy p (omegaHaarNamedEnergy_class p A) := rfl

def p3gPairName (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) : CSeq QStar :=
  mulSeq (constSeq omegaHalfQ) (addSeq (addSeq (p3gEnergyName p (omegaHaarNamedSum p A B))
    (negSeq (p3gEnergyName p A))) (negSeq (p3gEnergyName p B)))

theorem p3g_pair_name_class (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) :
    TreeR.mkR (p3gPairName p A B) = omegaHaarCompletion_pair p (omegaHaarNamedEnergy_class p A) (omegaHaarNamedEnergy_class p B) := rfl

def p3gCoefficientNames (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (A : OmegaHaarNamedEnergyCauchy o) (i : TreeN) : CSeq QStar :=
  p3gPairName o (p3fUnitIncrementName o b π i) A

theorem p3g_coefficient_names_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (A : OmegaHaarNamedEnergyCauchy o) (i : TreeN) :
    TreeR.mkR (p3gCoefficientNames o b π A i) = omegaHaarCompletion_pair o (p3fUnitIncrement o b π i) (omegaHaarNamedEnergy_class o A) := by
  unfold p3gCoefficientNames
  rw [p3g_pair_name_class,p3f_unit_name_class]

theorem p3g_coefficient_names_exist (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (X : R174Vector o) : ∃ c : TreeN → CSeq QStar, ∀ i,
      TreeR.mkR (c i) = omegaHaarCompletion_pair o (p3fUnitIncrement o b π i) X := by
  induction X using Quotient.ind with
  | _ A => exact ⟨p3gCoefficientNames o b π A,p3g_coefficient_names_class o b π A⟩

def p3gPrefix : TreeN → List TreeN
  | [] => []
  | _::n => n::p3gPrefix n

theorem p3g_prefix_mem (n i : TreeN) : InL i (p3gPrefix n) ↔ TreeN.PathLT i n := by
  induction n with
  | nil => exact ⟨fun h => h.elim,fun h => (TreeN.not_lt_zero i h).elim⟩
  | cons u n ih =>
    cases u
    change (i = n ∨ InL i (p3gPrefix n)) ↔ TreeN.PathLT i (TreeN.succ n)
    constructor
    · intro h
      rcases h with he | hm
      · rw [he]; exact TreeN.lt_succ_self n
      · exact TreeN.lt_trans (ih.mp hm) (TreeN.lt_succ_self n)
    · intro h
      have hl := TreeN.le_of_lt_succ h
      rcases TreeN.lt_or_eq_or_gt i n with hlt | he | hgt
      · exact Or.inr (ih.mpr hlt)
      · exact Or.inl he
      · exact (TreeN.lt_irrefl n (TreeN.lt_of_lt_of_le hgt hl)).elim

theorem p3g_prefix_nodup (n : TreeN) : NodupL (p3gPrefix n) := by
  induction n with
  | nil => trivial
  | cons u n ih =>
    change ¬ InL n (p3gPrefix n) ∧ NodupL (p3gPrefix n)
    exact ⟨fun h => TreeN.lt_irrefl n ((p3g_prefix_mem n n).mp h),ih⟩

def p3gFiniteProjection (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (F : List TreeN) (X : R174Vector o) : R174Vector o :=
  p3bFiniteLinearSum o F (p3fUnitIncrement o b π) (fun i => omegaHaarCompletion_pair o (p3fUnitIncrement o b π i) X)

theorem p3g_finite_projection_coefficient (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (F : List TreeN) (hF : NodupL F) (X : R174Vector o) (i : TreeN) (hi : InL i F) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gFiniteProjection o b (x::ρ) F X) =
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X :=
  p3f_unit_coefficient o b x ρ F hF _ i hi

theorem p3g_finite_projection_residual (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (F : List TreeN) (hF : NodupL F) (X : R174Vector o) (i : TreeN) (hi : InL i F) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i)
      (omegaHaarCompletion_difference o X (p3gFiniteProjection o b (x::ρ) F X)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right,p3g_finite_projection_coefficient o b x ρ F hF X i hi,add_neg_cancel]

theorem p3g_finite_projection_cross (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (F : List TreeN) (hF : NodupL F) (X : R174Vector o) :
    omegaHaarCompletion_pair o X (p3gFiniteProjection o b (x::ρ) F X) =
      omegaHaarCompletion_pair o (p3gFiniteProjection o b (x::ρ) F X) (p3gFiniteProjection o b (x::ρ) F X) := by
  let P := p3gFiniteProjection o b (x::ρ) F X
  change omegaHaarCompletion_pair o X P = omegaHaarCompletion_pair o P P
  unfold P p3gFiniteProjection
  rw [p3b_finite_linear_sum_pair o F _ _ X,p3f_unit_sum_pair o b x ρ F hF]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_pair_comm o X (p3fUnitIncrement o b (x::ρ) i)]

theorem p3g_finite_projection_pythagoras (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (F : List TreeN) (hF : NodupL F) (X : R174Vector o) :
    omegaHaarCompletion_pair o X X = omegaHaarCompletion_pair o (p3gFiniteProjection o b (x::ρ) F X) (p3gFiniteProjection o b (x::ρ) F X) +
      omegaHaarCompletion_pair o (omegaHaarCompletion_difference o X (p3gFiniteProjection o b (x::ρ) F X))
        (omegaHaarCompletion_difference o X (p3gFiniteProjection o b (x::ρ) F X)) := by
  let P := p3gFiniteProjection o b (x::ρ) F X
  have h : omegaHaarCompletion_pair o X P = omegaHaarCompletion_pair o P P := p3g_finite_projection_cross o b x ρ F hF X
  have h' : omegaHaarCompletion_pair o P X = omegaHaarCompletion_pair o P P := (omegaHaarCompletion_pair_comm o P X).trans h
  change omegaHaarCompletion_pair o X X = omegaHaarCompletion_pair o P P + omegaHaarCompletion_pair o (omegaHaarCompletion_difference o X P) (omegaHaarCompletion_difference o X P)
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,h,h',add_neg_cancel,neg_zero,add_zero,add_comm (omegaHaarCompletion_pair o P P),LocalStar.sub_add_cancel']

theorem p3g_bessel (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (F : List TreeN) (hF : NodupL F) (X : R174Vector o) :
    SComplex.sumRL F (fun i => omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X *
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) X) ≤ omegaHaarCompletion_pair o X X := by
  let P := p3gFiniteProjection o b (x::ρ) F X
  have h := p3g_finite_projection_pythagoras o b x ρ F hF X
  have he : omegaHaarCompletion_pair o P P ≤ omegaHaarCompletion_pair o X X := by
    rw [h]
    have hh := TreeR.add_le_add_left (omegaHaarCompletion_pair o P P)
      (omegaHaarCompletion_pair_nonneg o (omegaHaarCompletion_difference o X P))
    rw [add_zero] at hh
    exact hh
  unfold P p3gFiniteProjection at he
  rw [p3f_unit_sum_pair o b x ρ F hF] at he
  exact he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3gEnergyName
#print axioms LocalStar.Rootless.p3g_energy_name_class
#print axioms LocalStar.Rootless.p3gPairName
#print axioms LocalStar.Rootless.p3g_pair_name_class
#print axioms LocalStar.Rootless.p3gCoefficientNames
#print axioms LocalStar.Rootless.p3g_coefficient_names_class
#print axioms LocalStar.Rootless.p3g_coefficient_names_exist
#print axioms LocalStar.Rootless.p3gPrefix
#print axioms LocalStar.Rootless.p3g_prefix_mem
#print axioms LocalStar.Rootless.p3g_prefix_nodup
#print axioms LocalStar.Rootless.p3gFiniteProjection
#print axioms LocalStar.Rootless.p3g_finite_projection_coefficient
#print axioms LocalStar.Rootless.p3g_finite_projection_residual
#print axioms LocalStar.Rootless.p3g_finite_projection_cross
#print axioms LocalStar.Rootless.p3g_finite_projection_pythagoras
#print axioms LocalStar.Rootless.p3g_bessel
