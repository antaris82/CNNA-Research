import Phase3_0272.FTA.FLists
import Phase3_0272.FTA.FCoeffs

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

namespace Regression

def zeroName : Z := num (𝟘,𝟘)
def tail4 : List Z := [zeroName,zadd FTA.one FTA.one,zeroName]

theorem vZero : value zeroName = 𝟘 := by
    change (ofQ (𝟘:Q),ofQ (𝟘:Q)) = ((𝟘:F),(𝟘:F))
    rw [ofQ_zero]

theorem repeatedPair (z : C) : factors 𝟙 [I,-I,I,-I] z = (z*z+𝟙)*(z*z+𝟙) := by
    have hh : (z + -I)*(z + - -I) = z*z + 𝟙 := by
        rw [neg_neg,mul_comm,r87C_idDiff,ii,neg_neg]
    change (z + -I)*((z + - -I)*((z + -I)*((z + - -I)*𝟙))) = _
    rw [mul_one,hh,← mul_assoc,hh]

theorem doubleQuadratic (z : C) :
        horner 𝟙 [𝟙,𝟘,𝟙+𝟙,𝟘] z = (z*z+𝟙)*(z*z+𝟙) := by
    change (((𝟙*z+𝟘)*z+(𝟙+𝟙))*z+𝟘)*z+𝟙 = _
    rw [one_mul,add_zero,add_zero,mul_assoc,left_distrib (z*z+𝟙),mul_one,
        right_distrib (z*z) 𝟙,one_mul,right_distrib (z*z) (𝟙+𝟙),
        right_distrib 𝟙 𝟙,one_mul,add_assoc,add_assoc,add_assoc]

theorem actualQuartic :
        let rs := (monicFactors (FTA.one::tail4)).val
        Word.depth rs = s (s (s (s o))) ∧
        expand 𝟙 (rs.map value) = [𝟙,𝟘,𝟙+𝟙,𝟘] ∧
        ∀ z, factors 𝟙 (rs.map value) z = factors 𝟙 [I,-I,I,-I] z := by
    intro rs
    have eq : (FTA.one::tail4).map value = [𝟙,𝟘,𝟙+𝟙,𝟘] := by
        unfold tail4
        rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.map_nil,vAdd,vOne,vZero]
    refine ⟨(monicFactors _).property.1,(monicCoefficients _).trans eq,fun z => ?_⟩
    exact ((monicFactors (FTA.one::tail4)).property.2 z).symm.trans
        (by rw [eq,doubleQuadratic,repeatedPair])

theorem repeatedZero :
        let rs := (monicFactors [zeroName,zeroName,zeroName]).val
        Word.depth rs = s (s (s o)) ∧ expand 𝟙 (rs.map value) = [𝟘,𝟘,𝟘] := by
    refine ⟨(monicFactors _).property.1,(monicCoefficients _).trans ?_⟩
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_nil,vZero]

theorem nonmonic (cs : List Z) :
        let a := zneg FTA.one
        let h : value a * value a = 𝟙 := by
            change (-value FTA.one)*(-value FTA.one) = 𝟙
            rw [neg_mul_neg,vOne,one_mul]
        expand (value a) ((unitFactors a a h cs).val.map value) = cs.map value := by
    intro a h
    exact unitCoefficients a a h cs

theorem quarticLists (j : TreeN) :
        Word.depth ((producer FTA.one tail4).nodes j) = s (s (s (s o))) :=
    (producer FTA.one tail4).cardinal j

end Regression
end CNNA.WordPolar.Track.FTA
