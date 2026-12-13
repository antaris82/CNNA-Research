import Phase3_0152.StrongPrimitiveSeed
import Phase3_0152.PrimitiveWordEval
import Phase3_0150.JointResponseFiniteRanks

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "v₀" => fun o => p3daBinaryMode o []

def p3stTests (o : N) (v x : H o) : Prop :=
    ∀ w, ip o (p3psWord o w v) x = 𝟘

theorem p3st_reflection (o : N) (v x : H o) (a : OmegaHaarAnchorIndex)
    (h : p3stTests o v x) : p3stTests o v (R o a x) := by
    intro w
    rw [← omegaHaarCompletion_reflection_selfAdjoint]
    exact (by
        have h₀ := h (w ++ [a])
        unfold p3psWord at h₀
        rw [List.foldl_append] at h₀
        exact h₀)

theorem p3st_two_ne_zero : (omegaRealTwo : TreeR QStar) ≠ 𝟘 := by
    have h := TreeR.add_le_add_left (𝟙 : TreeR QStar) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [add_zero] at h
    change (𝟙 : TreeR QStar) ≤ omegaRealTwo at h
    intro he
    rw [he] at h
    exact TreeR.not_lt_of_le h TreeR.zero_lt_one

theorem p3st_projection (o : N) (v x : H o) (a : OmegaHaarAnchorIndex)
    (h : p3stTests o v x) : p3stTests o v (P o a x) := by
    intro w
    have h₀ := p3st_reflection o v x a h w
    rw [omegaHaarCompletion_pair_reflection_right,h w,neg_zero,add_zero] at h₀
    exact TreeR.mul_left_cancel_of_ne p3st_two_ne_zero
        (h₀.trans (mul_zero omegaRealTwo).symm)

theorem p3st_eval (o : N) (v : H o) (X : R181ResponseExpr) (x : H o)
    (h : p3stTests o v x) : p3stTests o v (r181ResponseEval o X x) := by
    induction X generalizing x with
    | unit => exact h
    | sector a => exact p3st_projection o v x a h
    | sum X Y hx hy =>
        intro w
        change ip o (p3psWord o w v) (omegaHaarCompletion_add o (r181ResponseEval o X x) (r181ResponseEval o Y x)) = 𝟘
        rw [omegaHaarCompletion_pair_add_right,hx x h w,hy x h w,zero_add]
    | scale r X hx =>
        intro w
        change ip o (p3psWord o w v) (omegaHaarCompletion_scale o r (r181ResponseEval o X x)) = 𝟘
        rw [omegaHaarCompletion_pair_scale_right,hx x h w,mul_zero]
    | product X Y hx hy =>
        exact hx (r181ResponseEval o Y x) (hy x h)

theorem p3st_seed_eq (o : N) :
    p3jrEta o (r249Base o TreeN.zero) (p3jrRoot TreeN.zero) = v₀ o := by
    unfold p3jrEta p3cxEtaAt
    change omegaHaarCompletion_rebase o o (r249Eta o TreeN.zero [r252CFirst TreeN.zero]) = _
    rw [omegaHaarCompletion_rebase_id,p3cw_eta_root]
    rfl

theorem p3st_primitive_seed_total (o : N) (v : H o)
    (hv : ∀ w : List OmegaHaarAnchorIndex, ip o (p3psWord o w v) (v₀ o) = 𝟘) :
    v = Z o := by
    apply p3jr_global_orbit_total o (r249Base o TreeN.zero) v
    intro X
    rw [p3st_seed_eq]
    exact p3st_eval o v X (v₀ o) hv []

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3st_reflection
#print axioms LocalStar.Rootless.p3st_two_ne_zero
#print axioms LocalStar.Rootless.p3st_projection
#print axioms LocalStar.Rootless.p3st_eval
#print axioms LocalStar.Rootless.p3st_seed_eq
#print axioms LocalStar.Rootless.p3st_primitive_seed_total
