import Phase3_0272.FTA.FRoot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def divN (r : Z) : List Z → List Z
    | [] => []
    | x::xs => evalN FTA.one (x::xs) r :: divN r xs

theorem vDiv (r : Z) (cs : List Z) :
        (divN r cs).map value = divided 𝟙 (value r) (cs.map value) := by
    induction cs with
    | nil => rfl
    | cons x xs ih => rw [divN,List.map_cons,vEval,ih,List.map_cons,divided]

theorem dDiv (r : Z) (cs : List Z) : Word.depth (divN r cs) = Word.depth cs := by
    induction cs with
    | nil => rfl
    | cons _ _ ih => exact congrArg TreeN.succ ih

def namedRoot (c : Z) : List Z → Z
    | [] => zneg c
    | x::xs => (Problem.mk c (x::xs) (byDegree _)).root

theorem namedRoot_ok (c : Z) (cs : List Z) :
        horner 𝟙 (value c::cs.map value) (value (namedRoot c cs)) = 𝟘 := by
    cases cs with
    | nil =>
        change (𝟙:C) * -value c + value c = 𝟘
        rw [one_mul,neg_add_cancel]
    | cons x xs => exact (Problem.mk c (x::xs) (byDegree _)).vanishes

def FactorList (a : C) (cs : List Z) := {rs : List Z //
    Word.depth rs = Word.depth cs ∧
        ∀ z, horner a (cs.map value) z = factors a (rs.map value) z}

def splitN : (n : TreeN) → (cs : List Z) → Word.depth cs = n → FactorList 𝟙 cs
    | [],[],_ => ⟨[],rfl,fun _ => rfl⟩
    | [],_::_,h => nomatch h
    | _::_,[],h => nomatch h
    | _::n,c::cs,h => by
        let r := namedRoot c cs
        let more := splitN n (divN r cs) ((dDiv r cs).trans (List.cons.inj h).2)
        refine ⟨r::more.val,congrArg TreeN.succ (more.property.1.trans (dDiv r cs)),fun z => ?_⟩
        rw [List.map_cons,divide_step 𝟙 z (value r),← vDiv,more.property.2,
            show horner 𝟙 (value c::cs.map value) (value r) = 𝟘 from namedRoot_ok c cs,add_zero]
        rfl

def monicFactors (cs : List Z) : FactorList 𝟙 cs := splitN _ cs rfl

theorem factorScale (a : C) (rs : List C) (z : C) :
        a * factors 𝟙 rs z = factors a rs z := by
    induction rs with
    | nil => exact mul_one _
    | cons r rs ih => rw [factors,factors,mul_left_comm,ih]

theorem vScale (b : Z) (cs : List Z) :
        (cs.map (zmul b)).map value = (cs.map value).map (fun c => value b*c) := by
    induction cs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,vMul,ih]

def unitFactors (a b : Z) (h : value a * value b = 𝟙) (cs : List Z) : FactorList (value a) cs := by
    let rs := monicFactors (cs.map (zmul b))
    refine ⟨rs.val,rs.property.1.trans (depthMap _ _),fun z => ?_⟩
    have H := rs.property.2 z
    have he := scale_eval (value a) (value b) (cs.map value) z
    rw [mul_comm (value b) (value a),h,← vScale,H] at he
    have hh := congrArg (fun x => value a*x) he.symm
    change value a*(value b*horner (value a) (cs.map value) z) = value a*factors 𝟙 _ z at hh
    rw [← mul_assoc,h,one_mul,factorScale] at hh
    exact hh

def unitRoot (a b : Z) (h : value a * value b = 𝟙) (c : Z) (cs : List Z) :
        {r : Z // horner (value a) (value c::cs.map value) (value r) = 𝟘} := by
    let r := namedRoot (zmul b c) (cs.map (zmul b))
    refine ⟨r,?_⟩
    have H := namedRoot_ok (zmul b c) (cs.map (zmul b))
    rw [vMul,vScale] at H
    have he := scale_eval (value a) (value b) (value c::cs.map value) (value r)
    rw [mul_comm (value b) (value a),h,List.map_cons,H] at he
    have hh := congrArg (fun x => value a*x) he
    change value a*𝟘 = value a*(value b*horner (value a) (value c::cs.map value) (value r)) at hh
    rw [mul_zero,← mul_assoc,h,one_mul] at hh
    exact hh.symm

end CNNA.WordPolar.Track.FTA
