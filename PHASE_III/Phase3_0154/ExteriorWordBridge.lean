import Phase3_0154.ExteriorJoin
import Phase3_0152.PrimitiveWordEval

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection

theorem p3ex_actual_word_existing (o : N) (gs : List CNNAExterior.Letter) (x : H o) :
    p3exActualWord o gs x = p3psWord o (gs.map (p3exCut o)) x := by
    induction gs generalizing x with
    | nil => rfl
    | cons g gs ih =>
        change p3exActualWord o gs (R o (p3exCut o g) x) =
            p3psWord o (gs.map (p3exCut o)) (R o (p3exCut o g) x)
        exact ih (R o (p3exCut o g) x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ex_actual_word_existing
