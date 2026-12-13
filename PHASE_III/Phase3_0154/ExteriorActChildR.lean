import Phase3_0154.ExteriorCoordinates

open CSR CRing TreeR TField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground PolyId


local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
local notation "b₀" => TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "q4" => TreeN.two
local notation "e" => p3daBinaryMode
local notation "qL" => fun o => r249Deep o b₀ q4 [c₀,c₀]
local notation "qR" => fun o => r249Deep o b₀ q4 [c₀,c₁]
local notation "sL" => fun o => r249Deep o b₀ b₀ [c₀]
local notation "sR" => fun o => r249Deep o b₀ b₀ [c₁]
local notation "L" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₀]
local notation "U" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₁]
local notation "halfQ" => (inv (𝟙+𝟙) : QStar)
local notation "kQ" => r248CEnergy b₀ q4

private theorem p3ex_01 : c₀ ≠ c₁ := by
    intro g
    cases congrArg Child.idx g

theorem p3ex_actual_childR (o : N) (s : P3exQ) :
    R o (p3exCut o CNNAExterior.Letter.childR) (p3exEvalQ o s) = p3exEvalQ o (p3exStepQ s CNNAExterior.Letter.childR) := by
    rcases s with ⟨a,b,c,u,t⟩
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_reflection_right]
    obtain ⟨_,_,g₁,g₂⟩ := p3ex_subcut_profiles o
    simp only [p3exCut,p3exEvalQ,p3exStepQ,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,p3ex_binary_subcut_child_fixed,p3ex_binary_subcut_other_child o c₁ c₀ (Ne.symm p3ex_01),g₁,g₂,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_zero_right,TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_neg,
        TreeR.ofQ_one,omegaRealTwo]
    exact p3ex_alg_childR (TreeR.ofQ a) (TreeR.ofQ b) (TreeR.ofQ c) (TreeR.ofQ u) (TreeR.ofQ t)
        (ip o w (e o [])) (ip o w (e o [c₀])) (ip o w (e o [c₁])) (ip o w (L o)) (ip o w (U o))
        (TreeR.ofQ kQ) (TreeR.ofQ halfQ)



end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ex_actual_childR
