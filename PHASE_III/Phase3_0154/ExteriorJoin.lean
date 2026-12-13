import Phase3_0154.ExteriorActBase
import Phase3_0154.ExteriorActChildL
import Phase3_0154.ExteriorActChildR
import Phase3_0154.ExteriorActOuterL
import Phase3_0154.ExteriorActOuterR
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

theorem p3ex_actual_step (o : N) (s : P3exQ) (g : CNNAExterior.Letter) :
    R o (p3exCut o g) (p3exEvalQ o s) = p3exEvalQ o (p3exStepQ s g) := by
    cases g
    · exact p3ex_actual_base o s
    · exact p3ex_actual_childL o s
    · exact p3ex_actual_childR o s
    · exact p3ex_actual_outerL o s
    · exact p3ex_actual_outerR o s

def p3exActualWord (o : N) (gs : List CNNAExterior.Letter) (x : H o) : H o :=
    gs.foldl (fun u g => R o (p3exCut o g) u) x

theorem p3ex_actual_fold (o : N) (gs : List CNNAExterior.Letter) (s : P3exQ) :
    p3exActualWord o gs (p3exEvalQ o s) = p3exEvalQ o (gs.foldl p3exStepQ s) := by
    unfold p3exActualWord
    induction gs generalizing s with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.foldl_cons]
        rw [p3ex_actual_step o s g]
        exact ih (p3exStepQ s g)

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ex_actual_step
#print axioms LocalStar.Rootless.p3ex_actual_fold

