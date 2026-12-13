import Phase3_0045.ProjectiveOrientation
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "D" => p3atLineDistance o b x ρ
local notation "DS" => p3auSignedDistance o b x ρ
local notation "M" => p3auBalancedPair o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ

def p3avContrast (σ : TreeN → Bool) (A B C : V) : TreeR QStar :=
  E (J A) B * E (J A) C + -(E (T σ A) B * E (T σ A) C)

local notation "G" => p3avContrast o b x ρ

private theorem p3av_cancel_cert : polyCheck
    (((vv i0)+(vv i1))+(-(vv i2))+(-(vv i1)))
    ((vv i0)+(-(vv i2))) = true := by decide +kernel

private theorem p3av_cancel (p d q : TreeR QStar) : p+d+ -q+ -d=p+ -q :=
  polyCheck_sound (ρ := lookup [p,d,q]) p3av_cancel_cert

theorem p3av_distance_contrast (σ : TreeN → Bool) (A B : V) (hu : E A A = 𝟙) :
    DS σ A B * DS σ A B + -(D A B * D A B) = G σ A B B := by
  have hp := p3at_line_distance_square o b x ρ A B hu
  have hq := p3au_signed_distance_square o b x ρ σ A B hu
  change (E A B*E A B+E (J A) B*E (J A) B)+D A B*D A B=E B B at hp
  change (E A B*E A B+E (T σ A) B*E (T σ A) B)+DS σ A B*DS σ A B=E B B at hq
  rw [add_assoc] at hp hq
  have he := CRing.add_left_cancel (hp.trans hq.symm)
  have hf := congrArg (fun z : TreeR QStar => z + -(E (T σ A) B*E (T σ A) B) + -(D A B*D A B)) he
  change (E (J A) B*E (J A) B+D A B*D A B)+ -(E (T σ A) B*E (T σ A) B)+ -(D A B*D A B) =
    (E (T σ A) B*E (T σ A) B+DS σ A B*DS σ A B)+ -(E (T σ A) B*E (T σ A) B)+ -(D A B*D A B) at hf
  rw [p3av_cancel,add_comm (E (T σ A) B*E (T σ A) B) (DS σ A B*DS σ A B),add_assoc (DS σ A B*DS σ A B),add_neg_cancel,add_zero] at hf
  exact hf.symm

theorem p3av_contrast_symm (σ : TreeN → Bool) (A B C : V) : G σ A B C = G σ A C B := by
  unfold p3avContrast
  rw [mul_comm (E (J A) B),mul_comm (E (T σ A) B)]

theorem p3av_contrast_add (σ : TreeN → Bool) (A B C L : V) :
    G σ A B (A₊ C L) = G σ A B C + G σ A B L := by
  unfold p3avContrast
  rw [p3h_pair_E_add_right,p3h_pair_E_add_right,left_distrib,left_distrib,neg_add,add_add_add_comm]

theorem p3av_contrast_scale (σ : TreeN → Bool) (A B C : V) (r : TreeR QStar) :
    G σ A B (Aₛ r C) = r * G σ A B C := by
  unfold p3avContrast
  rw [p3h_pair_E_scale_right,p3h_pair_E_scale_right,mul_left_comm (E (J A) B) r,
    mul_left_comm (E (T σ A) B) r,← mul_neg,← left_distrib]

def p3avContrastPlane (σ : TreeN → Bool) (A : V) (r s : TreeR QStar) : V :=
  A₊ (Aₛ r (J A)) (Aₛ s (T σ A))

local notation "W" => p3avContrastPlane o b x ρ

theorem p3av_plane_read (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s : TreeR QStar) :
    E (J (M i j)) (W σ (M i j) r s) = r ∧ E (T σ (M i j)) (W σ (M i j) r s) = s := by
  have ha := p3au_balanced_unit o b x ρ i j (fun eq => hs (congrArg σ eq))
  have hj := (p3h_pair_J_isometry o b x ρ (M i j) (M i j)).trans ha
  have ht := (p3v_signed_pair o b x ρ σ (M i j) (M i j)).trans ha
  have hc := p3au_signed_cross o b x ρ σ i j hs
  have hd := (p3m_pair_symm o b x ρ (J (M i j)) (T σ (M i j))).trans hc
  constructor
  · unfold p3avContrastPlane
    rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,hj,hd,mul_one,mul_zero,add_zero]
  · unfold p3avContrastPlane
    rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3h_pair_E_scale_right,hc,ht,mul_zero,mul_one,zero_add]

theorem p3av_plane_form (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j) (r s t v : TreeR QStar) :
    G σ (M i j) (W σ (M i j) r s) (W σ (M i j) t v) = r*t+ -(s*v) := by
  obtain ⟨hr,hs'⟩ := p3av_plane_read o b x ρ σ i j hs r s
  obtain ⟨ht,hv⟩ := p3av_plane_read o b x ρ σ i j hs t v
  unfold p3avContrast
  rw [hr,hs',ht,hv]

private theorem p3av_boost_cert : polyCheck
    (((vv i0)*(vv i2)+(vv i1)*(vv i3))*((vv i0)*(vv i4)+(vv i1)*(vv i5)) +
      -(((vv i1)*(vv i2)+(vv i0)*(vv i3))*((vv i1)*(vv i4)+(vv i0)*(vv i5))))
    (((vv i0)*(vv i0)+ -((vv i1)*(vv i1)))*((vv i2)*(vv i4)+ -((vv i3)*(vv i5)))) = true := by decide +kernel

theorem p3av_boost_factor (a d r s t v : TreeR QStar) :
    (a*r+d*s)*(a*t+d*v)+ -((d*r+a*s)*(d*t+a*v)) = (a*a+ -(d*d))*(r*t+ -(s*v)) :=
  polyCheck_sound (ρ := lookup [a,d,r,s,t,v]) p3av_boost_cert

theorem p3av_plane_boost (σ : TreeN → Bool) (i j : TreeN) (hs : σ i ≠ σ j)
    (a d r s t v : TreeR QStar) (hc : a*a+ -(d*d)=𝟙) :
    G σ (M i j) (W σ (M i j) (a*r+d*s) (d*r+a*s)) (W σ (M i j) (a*t+d*v) (d*t+a*v)) =
    G σ (M i j) (W σ (M i j) r s) (W σ (M i j) t v) := by
  rw [p3av_plane_form o b x ρ σ i j hs,p3av_plane_form o b x ρ σ i j hs,p3av_boost_factor,hc,one_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3avContrast
#print axioms LocalStar.Rootless.p3av_distance_contrast
#print axioms LocalStar.Rootless.p3av_contrast_symm
#print axioms LocalStar.Rootless.p3av_contrast_add
#print axioms LocalStar.Rootless.p3av_contrast_scale
#print axioms LocalStar.Rootless.p3avContrastPlane
#print axioms LocalStar.Rootless.p3av_plane_read
#print axioms LocalStar.Rootless.p3av_plane_form
#print axioms LocalStar.Rootless.p3av_boost_factor
#print axioms LocalStar.Rootless.p3av_plane_boost
