import Phase3_0046.ProjectiveContrast
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

local notation "half" => (TreeR.ofQ (eps (K := QStar) TreeN.one))
local notation "K" => TreeR QStar

def p3bmSignAverage : List (K × K) → K → K → K
  | [], a, b => a*b
  | (x,y)::xs, a, b => half*(p3bmSignAverage xs (a+x) (b+y)+p3bmSignAverage xs (a+ -x) (b+ -y))

def p3bmDiagonalSum : List (K × K) → K
  | [] => 𝟘
  | (x,y)::xs => x*y+p3bmDiagonalSum xs

private theorem p3bm_average_cert : polyCheck
    (((vv i0+vv i1)*(vv i2+vv i3)+vv i4)+((vv i0+ -(vv i1))*(vv i2+ -(vv i3))+vv i4))
    ((vv i0*vv i2+(vv i1*vv i3+vv i4))+(vv i0*vv i2+(vv i1*vv i3+vv i4))) = true := by decide +kernel

theorem p3bm_sign_average (xs : List (K × K)) (a b : K) :
    p3bmSignAverage xs a b = a*b+p3bmDiagonalSum xs := by
  induction xs generalizing a b with
  | nil => change a*b = a*b+𝟘; rw [add_zero]
  | cons p xs ih =>
    rcases p with ⟨x,y⟩
    change half*(p3bmSignAverage xs (a+x) (b+y)+p3bmSignAverage xs (a+ -x) (b+ -y)) = a*b+(x*y+p3bmDiagonalSum xs)
    rw [ih,ih]
    have he : ((a+x)*(b+y)+p3bmDiagonalSum xs)+((a+ -x)*(b+ -y)+p3bmDiagonalSum xs) =
        (a*b+(x*y+p3bmDiagonalSum xs))+(a*b+(x*y+p3bmDiagonalSum xs)) :=
      polyCheck_sound (ρ := lookup [a,x,b,y,p3bmDiagonalSum xs]) p3bm_average_cert
    rw [he,left_distrib,← right_distrib,r165Half_add,one_mul]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "G" => p3avContrast o b x ρ

theorem p3bm_constant_orientation_contrast (A X Y : V) : G (fun _ => true) A X Y = 𝟘 := by
  unfold p3avContrast
  rw [p3v_signed_all_true,add_neg_cancel]

theorem p3bm_negative_orientation_contrast (A X Y : V) : G (fun _ => false) A X Y = 𝟘 := by
  unfold p3avContrast
  rw [p3v_signed_all_false,p3m_pair_symm o b x ρ (p3hPairNeg o b x ρ (J A)) X,
    p3m_pair_symm o b x ρ (p3hPairNeg o b x ρ (J A)) Y,
    p3z_pair_neg_right,p3z_pair_neg_right,p3m_pair_symm o b x ρ X (J A),p3m_pair_symm o b x ρ Y (J A),neg_mul_neg,add_neg_cancel]

private theorem p3bm_flip_sign (s : Bool) : p3iSign (!s) = -p3iSign s := by
  cases s
  · change (𝟙 : K) = -(-𝟙); rw [neg_neg]
  · rfl

theorem p3bm_orientation_flip (σ : TreeN → Bool) (A : V) :
    p3vSignedJ o b x ρ (fun n => !(σ n)) A = p3hPairNeg o b x ρ (p3vSignedJ o b x ρ σ A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i; change p3iPairCoefficient o b x ρ (p3vSignedJ o b x ρ (fun n => !(σ n)) A) i = p3iPairCoefficient o b x ρ (p3hPairNeg o b x ρ (p3vSignedJ o b x ρ σ A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_signed_coeff_even,p3i_coeff_neg,p3v_signed_coeff_even,p3bm_flip_sign,neg_mul]
  · rw [p3v_signed_coeff_odd,p3i_coeff_neg,p3v_signed_coeff_odd,p3bm_flip_sign,neg_mul]

theorem p3bm_contrast_flip (σ : TreeN → Bool) (A X Y : V) : G (fun n => !(σ n)) A X Y = G σ A X Y := by
  unfold p3avContrast
  rw [p3bm_orientation_flip,p3m_pair_symm o b x ρ (p3hPairNeg o b x ρ (p3vSignedJ o b x ρ σ A)) X,
    p3m_pair_symm o b x ρ (p3hPairNeg o b x ρ (p3vSignedJ o b x ρ σ A)) Y,
    p3z_pair_neg_right,p3z_pair_neg_right,p3m_pair_symm o b x ρ X (p3vSignedJ o b x ρ σ A),
    p3m_pair_symm o b x ρ Y (p3vSignedJ o b x ρ σ A),neg_mul_neg]

theorem p3bm_four_orientation_mean (σ : TreeN → Bool) (A X Y : V) :
    half*(half*(G (fun _ => true) A X Y + G (fun _ => false) A X Y) +
      half*(G σ A X Y + G (fun n => !(σ n)) A X Y)) = half*G σ A X Y := by
  rw [p3bm_constant_orientation_contrast,p3bm_negative_orientation_contrast,p3bm_contrast_flip,
    add_zero,mul_zero,zero_add,left_distrib,← right_distrib,r165Half_add,one_mul]

local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ

def p3bmPairSignAverage (X Y : V) : List V → V → K
  | [], A => E A X * E A Y
  | U::us, A => half*(p3bmPairSignAverage X Y us (A₊ A U)+p3bmPairSignAverage X Y us (A₊ A (A₋ U)))

theorem p3bm_pair_sign_average (X Y : V) (us : List V) (A : V) :
    p3bmPairSignAverage o b x ρ X Y us A = E A X*E A Y+
      p3bmDiagonalSum (us.map (fun U => (E U X,E U Y))) := by
  induction us generalizing A with
  | nil => change E A X*E A Y = E A X*E A Y+𝟘; rw [add_zero]
  | cons U us ih =>
    change half*(p3bmPairSignAverage o b x ρ X Y us (A₊ A U)+p3bmPairSignAverage o b x ρ X Y us (A₊ A (A₋ U))) =
      E A X*E A Y+(E U X*E U Y+p3bmDiagonalSum (us.map (fun W => (E W X,E W Y))))
    rw [ih,ih]
    simp only [p3z_pair_add_left]
    rw [p3m_pair_symm o b x ρ (A₋ U) X,p3m_pair_symm o b x ρ (A₋ U) Y,
      p3z_pair_neg_right,p3z_pair_neg_right,p3m_pair_symm o b x ρ X U,p3m_pair_symm o b x ρ Y U]
    have he : ((E A X+E U X)*(E A Y+E U Y)+p3bmDiagonalSum (us.map (fun W => (E W X,E W Y))))+
        ((E A X+ -(E U X))*(E A Y+ -(E U Y))+p3bmDiagonalSum (us.map (fun W => (E W X,E W Y)))) =
        (E A X*E A Y+(E U X*E U Y+p3bmDiagonalSum (us.map (fun W => (E W X,E W Y)))))+
        (E A X*E A Y+(E U X*E U Y+p3bmDiagonalSum (us.map (fun W => (E W X,E W Y))))) :=
      polyCheck_sound (ρ := lookup [E A X,E U X,E A Y,E U Y,p3bmDiagonalSum (us.map (fun W => (E W X,E W Y)))]) p3bm_average_cert
    rw [he,left_distrib,← right_distrib,r165Half_add,one_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bmSignAverage
#print axioms LocalStar.Rootless.p3bmDiagonalSum
#print axioms LocalStar.Rootless.p3bm_sign_average
#print axioms LocalStar.Rootless.p3bm_constant_orientation_contrast
#print axioms LocalStar.Rootless.p3bm_negative_orientation_contrast

#print axioms LocalStar.Rootless.p3bm_orientation_flip
#print axioms LocalStar.Rootless.p3bm_contrast_flip
#print axioms LocalStar.Rootless.p3bm_four_orientation_mean
#print axioms LocalStar.Rootless.p3bmPairSignAverage
#print axioms LocalStar.Rootless.p3bm_pair_sign_average
