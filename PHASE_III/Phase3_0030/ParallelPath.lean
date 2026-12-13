import Phase3_0030.RotationChord
import Phase3_0028.CircleParameter
import Phase3_0026.ConjugatedResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "G" => p3adRealRotation o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "m" => (fun σ τ n => p3aaParityDebt σ τ (TreeN.succ n))
local notation "four" => (omegaRealTwo*omegaRealTwo)

def p3adParallelJ (σ τ : TreeN → Bool) (a d : TreeR QStar) (A : V) : V :=
  G (m σ τ) a d (Jσ σ (G (m σ τ) a (-d) A))

local notation "T" => p3adParallelJ o b x ρ

theorem p3ad_parallel_start (σ τ : TreeN → Bool) (A : V) : T σ τ 𝟙 𝟘 A = Jσ σ A := by
  unfold p3adParallelJ
  rw [neg_zero,p3ad_rotation_id,p3ad_rotation_id]

theorem p3ad_real_endpoint (σ τ : TreeN → Bool) (A : V) : G (m σ τ) (-𝟙) 𝟘 A = D (p3acDebtMask σ τ) A := by
  let a : CSeq QStar := constSeq (-𝟙)
  let d : CSeq QStar := constSeq 𝟘
  have ha : mkR a = -𝟙 := TreeR.ofQ_neg (𝟙 : QStar)
  have hd : mkR d = 𝟘 := rfl
  have h : mkR a*mkR a+mkR d*mkR d = 𝟙 := by rw [ha,hd,neg_mul_neg,mul_one,zero_mul,add_zero]
  change G (fun n => p3aaParityDebt σ τ (TreeN.succ n)) (-𝟙) 𝟘 A = _
  rw [← ha,← hd,p3ad_rotation_named o b x ρ _ a d h]
  exact p3ad_named_endpoint o b x ρ σ τ a d h ha hd A

theorem p3ad_parallel_end (σ τ : TreeN → Bool) (A : V) : T σ τ (-𝟙) 𝟘 A = Jσ τ A := by
  unfold p3adParallelJ
  rw [neg_zero,p3ad_real_endpoint,p3ad_real_endpoint]
  exact p3ac_parallel_endpoint o b x ρ σ τ A

theorem p3ad_parallel_pair (σ τ : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A B : V) : E (T σ τ a d A) (T σ τ a d B) = E A B := by
  unfold p3adParallelJ
  rw [p3ad_rotation_pair o b x ρ _ a d h,p3v_signed_pair,p3ad_rotation_pair o b x ρ _ a (-d) (p3ad_circle_neg a d h)]

theorem p3ad_parallel_skew (σ τ : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A B : V) : E (T σ τ a d A) B = -E A (T σ τ a d B) := by
  unfold p3adParallelJ
  rw [p3ad_rotation_adjoint o b x ρ _ a d h,p3v_signed_skew, p3ad_rotation_adjoint o b x ρ _ a (-d) (p3ad_circle_neg a d h),neg_neg]

theorem p3ad_parallel_square (σ τ : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A : V) : T σ τ a d (T σ τ a d A) = A₋ A := by
  unfold p3adParallelJ
  rw [p3ad_rotation_inverse o b x ρ _ a d h,p3v_signed_square,p3ad_rotation_neg,p3ad_rotation_inverse_right o b x ρ _ a d h]

theorem p3ad_parallel_chord (σ τ : TreeN → Bool) (a d f g : TreeR QStar) (h : a*a+d*d = 𝟙) (h' : f*f+g*g = 𝟙) (A : V) :
    δ (R (T σ τ a d A)) (R (T σ τ f g A)) ≤ four*(p3adChord a d f g*E A A) := by
  let k := m σ τ
  let B := Jσ σ (G k a (-d) A)
  let C := Jσ σ (G k f (-g) A)
  let q := p3adChord a d f g
  have hb : E B B = E A A := by
    change E (Jσ σ (G k a (-d) A)) (Jσ σ (G k a (-d) A)) = _
    rw [p3v_signed_pair,p3ad_rotation_energy o b x ρ k a (-d) (p3ad_circle_neg a d h)]
  have h1 := p3ad_rotation_chord_bound o b x ρ k a d f g B
  rw [hb] at h1
  have h2 := p3ad_rotation_chord_bound o b x ρ k a (-d) f (-g) A
  rw [p3ad_chord_neg] at h2
  have h3 := p3j_sqdist_triangle_bound o (R (G k a d B)) (R (G k f g B)) (R (G k f g C))
  rw [p3ad_rotation_distance o b x ρ k f g h' B C] at h3
  change δ (R (G k a d B)) (R (G k f g C)) ≤ omegaRealTwo*δ (R (G k a d B)) (R (G k f g B)) + omegaRealTwo*δ (R (Jσ σ (G k a (-d) A))) (R (Jσ σ (G k f (-g) A))) at h3
  rw [p3ab_skew_isometry_distance o b x ρ (Jσ σ) (p3v_signed_skew o b x ρ σ) (p3v_signed_pair o b x ρ σ)] at h3
  have he := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1) (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h2)
  have hf := TreeR.le_trans h3 he
  change δ (R (T σ τ a d A)) (R (T σ τ f g A)) ≤ omegaRealTwo*(q*E A A)+omegaRealTwo*(q*E A A) at hf
  have hh : omegaRealTwo*(q*E A A)+omegaRealTwo*(q*E A A) = four*(q*E A A) := by
    rw [mul_assoc,omegaRealTwo_mul_eq_add (omegaRealTwo*(q*E A A))]
  rw [hh] at hf
  exact hf

def p3adOrientationPath (σ τ : TreeN → Bool) (s : TreeR QStar) (A : V) : V := T σ τ (p3abCircleA s) (p3abCircleD s) A

local notation "F" => p3adOrientationPath o b x ρ

theorem p3ad_path_start (σ τ : TreeN → Bool) (A : V) : F σ τ (-𝟙) A = Jσ σ A := by
  unfold p3adOrientationPath
  rw [p3ab_circle_start.1,p3ab_circle_start.2,p3ad_parallel_start]

theorem p3ad_path_end (σ τ : TreeN → Bool) (A : V) : F σ τ 𝟙 A = Jσ τ A := by
  unfold p3adOrientationPath
  rw [p3ab_circle_end.1,p3ab_circle_end.2,p3ad_parallel_end]

theorem p3ad_path_pair (σ τ : TreeN → Bool) (s : TreeR QStar) (A B : V) : E (F σ τ s A) (F σ τ s B) = E A B :=
  p3ad_parallel_pair o b x ρ σ τ _ _ (p3ab_circle_unit s) A B

theorem p3ad_path_skew (σ τ : TreeN → Bool) (s : TreeR QStar) (A B : V) : E (F σ τ s A) B = -E A (F σ τ s B) :=
  p3ad_parallel_skew o b x ρ σ τ _ _ (p3ab_circle_unit s) A B

theorem p3ad_path_square (σ τ : TreeN → Bool) (s : TreeR QStar) (A : V) : F σ τ s (F σ τ s A) = A₋ A :=
  p3ad_parallel_square o b x ρ σ τ _ _ (p3ab_circle_unit s) A

theorem p3ad_path_lipschitz_square (σ τ : TreeN → Bool) (s t : TreeR QStar) (A : V) :
    δ (R (F σ τ s A)) (R (F σ τ t A)) ≤ four*(four*((s+ -t)*(s+ -t))*E A A) := by
  have he := p3ad_parallel_chord o b x ρ σ τ _ _ _ _ (p3ab_circle_unit s) (p3ab_circle_unit t) A
  change δ (R (F σ τ s A)) (R (F σ τ t A)) ≤ four*(p3abCircleChord s t*E A A) at he
  have hc := TreeR.mul_le_mul_of_nonneg_left (p3h_pair_E_nonneg o b x ρ A) (p3ab_circle_chord_bound s t)
  rw [mul_comm (E A A) (p3abCircleChord s t),mul_comm (E A A) (four*((s+ -t)*(s+ -t)))] at hc
  exact TreeR.le_trans he (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg omegaRealTwo) hc)

def p3adPathResponseExpr (σ τ : TreeN → Bool) (s : TreeR QStar) (n : TreeN) : R181ResponseExpr :=
  p3lCompressionExpr o b x ρ (F σ τ s) (p3gPrefix (p3gTwice n)) (p3gPrefix (p3gTwice n))

theorem p3ad_path_response_strong (σ τ : TreeN → Bool) (s : TreeR QStar) (A : V) :
    OmegaHaarCompletionConverges o (fun n => r181ResponseEval o (p3adPathResponseExpr o b x ρ σ τ s n) (R A)) (R (F σ τ s A)) := by
  unfold p3adPathResponseExpr
  let S := F σ τ s
  have hs := p3ad_path_skew o b x ρ σ τ s
  apply p3l_compression_strong o b x ρ S (p3z_skew_zero o b x ρ S hs) (p3z_skew_add o b x ρ S hs) (p3o_pair_skew_scalar o b x ρ S hs) 𝟙
  intro B C
  change δ (R (S B)) (R (S C)) ≤ 𝟙*δ (R B) (R C)
  rw [p3ab_skew_isometry_distance o b x ρ S hs (p3ad_path_pair o b x ρ σ τ s),one_mul]
  exact TreeR.le_refl _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3adParallelJ
#print axioms LocalStar.Rootless.p3ad_parallel_start
#print axioms LocalStar.Rootless.p3ad_real_endpoint
#print axioms LocalStar.Rootless.p3ad_parallel_end
#print axioms LocalStar.Rootless.p3ad_parallel_pair
#print axioms LocalStar.Rootless.p3ad_parallel_skew
#print axioms LocalStar.Rootless.p3ad_parallel_square
#print axioms LocalStar.Rootless.p3ad_parallel_chord
#print axioms LocalStar.Rootless.p3adOrientationPath
#print axioms LocalStar.Rootless.p3ad_path_start
#print axioms LocalStar.Rootless.p3ad_path_end
#print axioms LocalStar.Rootless.p3ad_path_pair
#print axioms LocalStar.Rootless.p3ad_path_skew
#print axioms LocalStar.Rootless.p3ad_path_square
#print axioms LocalStar.Rootless.p3ad_path_lipschitz_square
#print axioms LocalStar.Rootless.p3adPathResponseExpr
#print axioms LocalStar.Rootless.p3ad_path_response_strong
