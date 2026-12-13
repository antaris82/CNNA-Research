import Phase3_0151.CrossedDyads
import Phase3_0152.PrimitiveWordSupport

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

section
variable (o : N) (b d : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "a" => r249Base o b
local notation "q" => r249Deep o b d (c::ρ)
local notation "m" => r249Deep o b b (c::ρ)
local notation "η" => r249Eta o b (c::ρ)
local notation "κ" => r249CK b (c::ρ)
local notation "F" => p3qdFeed o b d c ρ

private theorem p3ang_meet_le_base : OmegaHaarAnchorLE m a :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨c::ρ,rfl⟩⟩

private theorem p3ang_meet_le_deep (h : TreeN.PathLT b d) : OmegaHaarAnchorLE m q :=
    ⟨TreeN.le_of_lt h, OmegaSelectedWordReach.origin⟩

theorem p3ang_dark_deep_energy (h : TreeN.PathLT b d) (x : H o) (hx : P o q x = Z o) :
    ip o (P o q (R o a x)) (P o q (R o a x)) =
      (omegaRealTwo * omegaRealTwo) * ((TreeR.ofQ (r248CEnergy b d) * ip o x η) * ip o x η) := by
    have hm : P o m x = Z o := by
        rw [← omegaHaarCompletion_reminimize_nested_down o m q (p3ang_meet_le_deep o b d c ρ h) x,
            hx, omegaHaarCompletion_reminimize_zero]
    have he : P o q (R o a x) = S o omegaRealTwo (F x) := by
        apply omegaHaarCompletion_pair_ext o
        intro z
        unfold omegaHaarCompletion_reflection p3qdFeed
        simp only [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, hx, hm,
            omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_zero_right, neg_zero, add_zero]
    rw [he, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
        ← mul_assoc, p3qd_feed_pair o b d c ρ h]

theorem p3ang_dark_base_energy (h : TreeN.PathLT b d) (x : H o) (hx : P o a x = Z o) :
    ip o (P o a (R o q x)) (P o a (R o q x)) =
      omegaRealTwo * (omegaRealTwo * ((κ * ip o (F η) x) * ((κ * ip o (F η) x) * ip o η η))) := by
    have hm : P o m x = Z o := by
        rw [← omegaHaarCompletion_reminimize_nested_down o m a (p3ang_meet_le_base o b c ρ) x,
            hx, omegaHaarCompletion_reminimize_zero]
    have he : P o a (R o q x) = S o omegaRealTwo (S o (κ * ip o (F η) x) η) := by
        rw [← p3qd_flip_dyad o b d c ρ h x]
        apply omegaHaarCompletion_pair_ext o
        intro z
        unfold omegaHaarCompletion_reflection
        simp only [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, hx, hm,
            omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_zero_right, neg_zero, add_zero]
    rw [he]
    simp only [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right]; rw [mul_left_comm (κ * ip o (F η) x) omegaRealTwo]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ang_dark_deep_energy
#print axioms LocalStar.Rootless.p3ang_dark_base_energy
