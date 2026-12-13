import Phase3_0116.PrimitiveWordGroup

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection

def p3psWord (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p) : H p :=
    cuts.foldl (fun y a => R p a y) x

theorem p3ps_word_existing (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p) :
    p3psWord p cuts x = r181ResponseEval p (p3dkPrimitiveWordExpr (p3dnReverseWord cuts)) x := by
    induction cuts generalizing x with
    | nil => rfl
    | cons a cuts ih =>
        change p3psWord p cuts (R p a x) = r181ResponseEval p
            (p3dkPrimitiveWordExpr (ListOps.appL (p3dnReverseWord cuts) [a])) x
        rw [ih, p3dn_word_append]
        change r181ResponseEval p (p3dkPrimitiveWordExpr (p3dnReverseWord cuts)) (R p a x) =
            r181ResponseEval p (p3dkPrimitiveWordExpr (p3dnReverseWord cuts))
                (r181ResponseEval p (r186ReflectionExpr a) x)
        rw [r186ReflectionExpr_eval]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ps_word_existing
