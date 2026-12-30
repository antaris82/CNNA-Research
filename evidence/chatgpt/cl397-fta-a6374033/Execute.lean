import FNative

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def tZero := num (𝟘,𝟘)
def tVec : List Z := [tZero,zadd FTA.one FTA.one,tZero]
def atPoint (w z : Point) := decide (radius w z ≤ 𝟘)
def atI (u : Point) := atPoint u (𝟘,𝟙) || atPoint u (𝟘,-𝟙)
def checkLinear (k : TreeN) :=
    match (producer tZero []).nodes k with
    | [w] => atPoint w (𝟘,𝟘)
    | _ => false
def checkQuad (k : TreeN) :=
    match (producer FTA.one [tZero]).nodes k with
    | [u,v] => atI u && atI v && !(atPoint u v)
    | _ => false
def quarticRoot (k : TreeN) := atI (sample k (namedRoot FTA.one tVec))

def checkRepeat :=
    match (producer tZero [tZero]).nodes o with
    | [u,v] => atPoint u (𝟘,𝟘) && atPoint v (𝟘,𝟘)
    | _ => false

def far : Point := (𝟙+𝟙,-𝟙)

def scanFar := locate (fun v => atPoint v far) (fun _ => constSeq 𝟘) (𝟙+𝟙) (by
    refine ⟨far,?_,?_⟩
    · unfold atPoint
      apply decide_eq_true
      unfold radius
      rw [add_neg_cancel,add_neg_cancel,abs_zero,ite_self]
      exact TOField.le_refl _
    · change ofQ 𝟘 < (ofQ (𝟙+𝟙) : F)
      rw [ofQ_zero,ofQ_add,ofQ_one]
      exact sump z1 (weak z1))

def checkNonmonic :=
    let a := zneg FTA.one
    let h : value a * value a = 𝟙 := by
        change (-value FTA.one)*(-value FTA.one) = 𝟙
        rw [neg_mul_neg,vOne,one_mul]
    atPoint (sample o (unitRoot a a h (num (𝟙+𝟙,-𝟙)) []).val) far

def checkScaled :=
    let a := zneg FTA.one
    let h : value a * value a = 𝟙 := by
        change (-value FTA.one)*(-value FTA.one) = 𝟙
        rw [neg_mul_neg,vOne,one_mul]
    match (solve a a h [num (𝟙+𝟙,-𝟙)]).nodes (s o) with
    | [w] => atPoint w far
    | _ => false

#eval checkScaled
#eval atPoint scanFar.val far
#eval checkNonmonic
#eval checkLinear o
#eval checkLinear (s o)
#eval quarticRoot o
#eval quarticRoot (s o)
#eval checkQuad o
#eval checkRepeat

end CNNA.WordPolar.Track.FTA
