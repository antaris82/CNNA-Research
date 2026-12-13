import Phase3_0151.CrossedMeet

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

section

variable (o : N) (b d : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)

local notation "p" => r249Base o b
local notation "q" => r249Deep o b d (c::ρ)
local notation "m" => r249Deep o b b (c::ρ)
local notation "η" => r249Eta o b (c::ρ)
local notation "κ" => r249CK b (c::ρ)

def p3qdFeed (x : H o) : H o := D o (P o q (P o p x)) (P o m x)

private theorem p3qd_le_left : OmegaHaarAnchorLE m p :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨c::ρ,rfl⟩⟩

private theorem p3qd_le_right (h : TreeN.PathLT b d) : OmegaHaarAnchorLE m q :=
    ⟨TreeN.le_of_lt h, OmegaSelectedWordReach.origin⟩

theorem p3qd_feed_pair (h : TreeN.PathLT b d) (x y : H o) :
    ip o (p3qdFeed o b d c ρ x) (p3qdFeed o b d c ρ y) =
      (TreeR.ofQ (r248CEnergy b d) * ip o y η) * ip o x η := by
    unfold p3qdFeed
    simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right]
    rw [omegaHaarCompletion_reminimize_selfAdjoint o q (P o p x) (P o q (P o p y)),
        omegaHaarCompletion_reminimize_idem, omegaHaarCompletion_reminimize_selfAdjoint o p x,
        show P o p (P o q (P o p y)) = omegaHaarAngle o p q y from rfl,
        p3qm_crossed_meet o b d h c ρ y, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right]
    rw [omegaHaarCompletion_reminimize_selfAdjoint o q (P o p x) (P o m y),
        omegaHaarCompletion_reminimize_nested_up _ _ _ (p3qd_le_right o b d c ρ h),
        omegaHaarCompletion_reminimize_selfAdjoint o p x (P o m y),
        omegaHaarCompletion_reminimize_nested_up _ _ _ (p3qd_le_left o b c ρ)]
    rw [omegaHaarCompletion_pair_comm o (P o m x) (P o q (P o p y)),
        omegaHaarCompletion_reminimize_selfAdjoint o q (P o p y) (P o m x),
        omegaHaarCompletion_reminimize_nested_up _ _ _ (p3qd_le_right o b d c ρ h),
        omegaHaarCompletion_reminimize_selfAdjoint o p y (P o m x),
        omegaHaarCompletion_reminimize_nested_up _ _ _ (p3qd_le_left o b c ρ),
        omegaHaarCompletion_pair_comm o y (P o m x), omegaHaarCompletion_reminimize_selfAdjoint o m x y]
    rw [omegaHaarCompletion_reminimize_selfAdjoint o m x (P o m y),
        omegaHaarCompletion_reminimize_idem]
    simp only [add_neg_cancel, neg_zero, add_zero, add_assoc]

theorem p3qd_feed_scale (r : TreeR QStar) (x : H o) :
    p3qdFeed o b d c ρ (S o r x) = S o r (p3qdFeed o b d c ρ x) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold p3qdFeed
    simp only [omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right, left_distrib, mul_neg]

theorem p3qd_feed_difference (x y : H o) :
    p3qdFeed o b d c ρ (D o x y) = D o (p3qdFeed o b d c ρ x) (p3qdFeed o b d c ρ y) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold p3qdFeed
    simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_pair_difference_right]
    have h := LocalStar.sub_add_sub_comm (ip o z (P o q (P o p x))) (ip o z (P o q (P o p y)))
        (-ip o z (P o m x)) (-ip o z (P o m y))
    simp only [neg_add, neg_neg] at h ⊢
    exact h

theorem p3qd_feed_dyad (h : TreeN.PathLT b d) (x : H o) :
    p3qdFeed o b d c ρ x = S o (κ * ip o x η) (p3qdFeed o b d c ρ η) := by
    let a := κ * ip o x η
    let v := D o x (S o a η)
    have hv : ip o v η = 𝟘 := by
        unfold v a
        rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_scale_left,
            mul_right_comm κ (ip o x η) (ip o η η), r249_eta_norm, r249C_kappa, one_mul, add_neg_cancel]
    have hz : p3qdFeed o b d c ρ v = Z o := by
        apply (omegaHaarCompletion_pair_definite o _).mp
        rw [p3qd_feed_pair o b d c ρ h, hv, mul_zero]
    unfold v at hz
    rw [p3qd_feed_difference, p3qd_feed_scale] at hz
    exact (omegaHaarCompletion_difference_zero_iff o _ _).mp hz

theorem p3qd_flip_dyad (h : TreeN.PathLT b d) (x : H o) :
    D o (P o p (P o q x)) (P o m x) =
        S o (κ * ip o (p3qdFeed o b d c ρ η) x) η := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    have hh : ip o z (D o (P o p (P o q x)) (P o m x)) =
        ip o (p3qdFeed o b d c ρ z) x := by
        unfold p3qdFeed
        rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_left,
            ← omegaHaarCompletion_reminimize_selfAdjoint, ← omegaHaarCompletion_reminimize_selfAdjoint,
            ← omegaHaarCompletion_reminimize_selfAdjoint o m z x]
    rw [hh, p3qd_feed_dyad o b d c ρ h z, omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right, mul_right_comm]

theorem p3qd_commutator_dyads (h : TreeN.PathLT b d) (x : H o) :
    omegaHaarCompletion_commutator o p q x =
      D o (S o (κ * ip o (p3qdFeed o b d c ρ η) x) η)
        (S o (κ * ip o x η) (p3qdFeed o b d c ρ η)) := by
    rw [← p3qd_flip_dyad o b d c ρ h, ← p3qd_feed_dyad o b d c ρ h]
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold p3qdFeed omegaHaarCompletion_commutator
    simp only [omegaHaarCompletion_pair_difference_right, neg_add, neg_neg]
    rw [add_assoc, ← add_assoc (-ip o z (P o m x)), add_comm (-ip o z (P o m x)),
        add_assoc, neg_add_cancel, add_zero]

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qd_feed_pair
#print axioms LocalStar.Rootless.p3qd_feed_scale
#print axioms LocalStar.Rootless.p3qd_feed_difference
#print axioms LocalStar.Rootless.p3qd_feed_dyad
#print axioms LocalStar.Rootless.p3qd_flip_dyad
#print axioms LocalStar.Rootless.p3qd_commutator_dyads
