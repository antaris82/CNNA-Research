import Phase3_0244.CL205HArmBoost

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics
open Energy PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => R174Vector
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "R" => r181AlgebraRep
local notation "X" => ffLateralOut

theorem dyad_derivative (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (m n : TreeN) (u : H p) :
    R p (globalClock p g hg (hArmDyad p g m n)) u =
        S p ((ffO6LadderCount m + -ffO6LadderCount n) * B p (X p g n) u) (X p g m) := by
    obtain ⟨k,hk⟩ := globalClock_eventually p g hg (hArmDyad p g m n)
    let l := TreeN.succ (TreeN.maxN (TreeN.maxN m n) k)
    have h₁ : TreeN.PathLE k l := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_succ _)
    have h₂ : TreeN.PathLT (TreeN.maxN m n) l :=
        TreeN.lt_of_le_of_lt (TreeN.le_maxN_left _ _) (TreeN.lt_succ_self _)
    have hm := (clockCut_mode p g l m).2 (TreeN.lt_of_le_of_lt (TreeN.le_maxN_left m n) h₂)
    have hn := (clockCut_mode p g l n).2 (TreeN.lt_of_le_of_lt (TreeN.le_maxN_right m n) h₂)
    have he := r181AlgebraStar_adjoint p (clockCut p g l) (X p g n) u
    rw [clockCut_star, hn, omegaHaarCompletion_pair_scale_left] at he
    rw [hk l h₁, clockBracket, r181AlgebraAdd_rep, r181AlgebraScale_rep,
        r181AlgebraMul_rep, r181AlgebraMul_rep, h_arm_dyad_read, h_arm_dyad_read,
        r181AlgebraRep_scale, hm, ← he]
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        neg_mul, one_mul, right_distrib, mul_assoc]
    rw [← mul_assoc, mul_comm (B p (X p g n) u), mul_assoc]

def armTurn (p : N) (g : FFLateralSite) (hg : g.arity = o) :=
    R p (globalClock p g hg (hArmBoost p g))

theorem arm_turn_eq (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    armTurn p g hg = r175SimpleAction p (X p g i) (X p g o) := by
    funext u
    have h1 : ffO6LadderCount i = 𝟙 := by
        change ofQ ((𝟙 : QStar) + 𝟘) = _
        rw [add_zero,ofQ_one]
    have h0 : ffO6LadderCount o = 𝟘 := ofQ_zero
    rw [armTurn,hArmBoost,globalClock_add,r181AlgebraAdd_rep,
        dyad_derivative,dyad_derivative,h1,h0,zero_add,neg_zero,add_zero,neg_mul,
        one_mul,one_mul,omegaHaarCompletion_pair_comm p (X p g i),
        omegaHaarCompletion_pair_comm p (X p g o),omegaHaarCompletion_add_comm]
    rfl

theorem arm_turn_skew (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    OmegaHaarSkewOperator p (armTurn p g hg) := by
    rw [arm_turn_eq]
    exact r175SimpleAction_skew _ _ _

theorem arm_frame (p : N) (g : FFLateralSite) :
    r170OrthonormalFrame p (X p g i) (X p g o) :=
    ⟨ff_o6_lateral_unit p g _, ff_o6_lateral_unit p g _,
     (ff_buffer_arm_gram p g.node g.arity g.out).2 o i (fun h => nomatch h)⟩

theorem arm_turn_square (p : N) (g : FFLateralSite) (hg : g.arity = o) (u : H p) :
    armTurn p g hg (armTurn p g hg u) =
    omegaHaarCompletion_neg p (r174PlaneProjection p (X p g i) (X p g o) u) := by
    rw [arm_turn_eq,r176Simple_square p _ _ (arm_frame p g)]

end LocalStar.Rootless.ResponseDynamics
