import Phase3_0272.FTA.FFactors

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def liftLinear (a r w : C) : List C → List C
    | [] => [w + -(a*r)]
    | x::xs => (w + -(x*r)) :: liftLinear a r x xs

def expand (a : C) : List C → List C
    | [] => []
    | r::rs => liftLinear a r 𝟘 (expand a rs)

theorem undo (a r c : C) (cs : List C) :
        liftLinear a r (horner a (c::cs) r) (divided a r cs) = c::cs := by
    induction cs generalizing c with
    | nil =>
        change [a*r+c + -(a*r)] = _
        rw [add_right_comm,add_neg_cancel,zero_add]
    | cons x xs ih =>
        rw [divided,liftLinear,ih,horner]
        rw [add_right_comm,add_neg_cancel,zero_add]

theorem coeffN (n : TreeN) (cs : List Z) (h : Word.depth cs = n) :
        expand 𝟙 ((splitN n cs h).val.map value) = cs.map value := by
    induction n generalizing cs with
    | nil =>
        cases cs with
        | nil => rfl
        | cons => cases h
    | cons j n ih =>
        cases cs with
        | nil => cases h
        | cons c cs =>
            let r := namedRoot c cs
            have he := (dDiv r cs).trans (List.cons.inj h).2
            change expand 𝟙 ((r::(splitN n (divN r cs) he).val).map value) = _
            rw [List.map_cons,expand,ih,vDiv,List.map_cons]
            have H := undo 𝟙 (value r) (value c) (cs.map value)
            rw [namedRoot_ok] at H
            exact H

theorem monicCoefficients (cs : List Z) :
        expand 𝟙 ((monicFactors cs).val.map value) = cs.map value := coeffN _ cs rfl

theorem liftScale (a r w : C) (cs : List C) :
        (liftLinear 𝟙 r w cs).map (fun x => a*x) =
            liftLinear a r (a*w) (cs.map (fun x => a*x)) := by
    induction cs generalizing w with
    | nil =>
        change [a*(w + -(𝟙*r))] = [a*w + -(a*r)]
        rw [one_mul,left_distrib,mul_neg]
    | cons x xs ih =>
        rw [liftLinear,List.map_cons,List.map_cons,liftLinear,ih,left_distrib,mul_neg,mul_assoc]

theorem expandScale (a : C) (rs : List C) :
        (expand 𝟙 rs).map (fun x => a*x) = expand a rs := by
    induction rs with
    | nil => rfl
    | cons x xs ih => rw [expand,liftScale,mul_zero,ih,expand]

theorem unitCoefficients (a b : Z) (h : value a * value b = 𝟙) (cs : List Z) :
        expand (value a) ((unitFactors a b h cs).val.map value) = cs.map value := by
    let ys := cs.map (zmul b)
    change expand (value a) ((monicFactors ys).val.map value) = _
    rw [← expandScale,monicCoefficients]
    unfold ys
    rw [vScale,List.map_map]
    have H : ((fun x => value a*x) ∘ (fun x => value b*x)) = (id : C → C) := by
        funext x
        change value a*(value b*x) = x
        rw [← mul_assoc,h,one_mul]
    rw [H,List.map_id]

theorem everyEntry (a : C) (cs : List Z) (rs : FactorList a cs) (r : Z) (h : r ∈ rs.val) :
        horner a (cs.map value) (value r) = 𝟘 := by
    rw [rs.property.2,← factorScale,zeroFactor _ _ (List.mem_map.mpr ⟨r,h,rfl⟩),mul_zero]

end CNNA.WordPolar.Track.FTA
