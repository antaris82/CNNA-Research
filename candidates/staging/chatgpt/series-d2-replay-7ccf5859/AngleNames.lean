import AngleDyadic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic

namespace CNNA.D2AngleNames
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "Q" => QStar
local notation "S" => CSeq QStar
local notation "N" => S × S
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def value (z : N) : C := (mkR z.1,mkR z.2)

def sqrtName (x : S) : S :=
    mulSeq (constSeq (r84C_T (r84C_k x)))
      (r82C_sqrtSeq (mulSeq (constSeq (r84C_E (r84C_k x))) x))

theorem sqrt_name (x : S) : mkR (sqrtName x) = r84C_sqrtR (mkR x) := by
    rw [r84C_sqrtR_mk,r84C_sqk]
    rfl

def normName (z : N) : S := addSeq (mulSeq z.1 z.1) (mulSeq z.2 z.2)

theorem norm_name (z : N) : mkR (normName z) = D (value z) := rfl

def modulusName (z : N) : S := sqrtName (normName z)

theorem modulus_name (z : N) : mkR (modulusName z) = r86D_complexModulus (value z) := by
    rw [modulusName,sqrt_name,norm_name,r86D_complexModulus]

def halfReName (z : N) : S := sqrtName (mulSeq (addSeq (modulusName z) z.1) (constSeq (eps (K := QStar) TreeN.one)))
def halfImName (z : N) : S := sqrtName (mulSeq (addSeq (modulusName z) (negSeq z.1)) (constSeq (eps (K := QStar) TreeN.one)))

theorem half_re_name (z : N) : mkR (halfReName z) = (r86D_upperCandidate (value z)).1 := by
    rw [halfReName,sqrt_name,← mul_mk,← add_mk,modulus_name]
    rfl

theorem half_im_name (z : N) : mkR (halfImName z) = (r86D_upperCandidate (value z)).2 := by
    rw [halfImName,sqrt_name,← mul_mk,← add_mk,modulus_name,← neg_mk]
    rfl

def halfName (i : Bool) (z : N) : N := (halfReName z,if i then halfImName z else negSeq (halfImName z))

theorem half_name (i : Bool) (z : N) : value (halfName i z) = half i (value z) := by
    cases i
    · apply Prod.ext
      · exact half_re_name z
      · change mkR (negSeq (halfImName z)) = -((r86D_upperCandidate (value z)).2)
        rw [← neg_mk,half_im_name]
    · exact Prod.ext (half_re_name z) (half_im_name z)

def rootName (i : Bool) (z : N) : TreeN → N
    | [] => z
    | _::k => halfName i (rootName i z k)

theorem root_name (i : Bool) (z : N) (k : TreeN) : value (rootName i z k)=rootAt i (value z) k := by
    induction k with
    | nil => rfl
    | cons h n ih =>
      cases h
      change value (halfName i (rootName i z n)) = half i (rootAt i (value z) n)
      rw [half_name,ih]

def oneName : N := (constSeq 𝟙,constSeq 𝟘)

def mulName (z w : N) : N :=
    (addSeq (mulSeq z.1 w.1) (negSeq (mulSeq z.2 w.2)),addSeq (mulSeq z.2 w.1) (mulSeq z.1 w.2))

theorem mul_name (z w : N) : value (mulName z w)=M (value z) (value w) := rfl

def powerName (z : N) : TreeN → N
    | [] => oneName
    | _::k => mulName z (powerName z k)

theorem power_name (z : N) (k : TreeN) : value (powerName z k)=ref (value z) k := by
    induction k with
    | nil => rfl
    | cons h n ih =>
      cases h
      change value (mulName z (powerName z n))=M (value z) (ref (value z) n)
      rw [mul_name,ih]

theorem root_power_name (i : Bool) (z : N) (k j : TreeN) :
        value (powerName (rootName i z k) j)=ref (rootAt i (value z) k) j := by
    rw [power_name,root_name]

end CNNA.D2AngleNames
