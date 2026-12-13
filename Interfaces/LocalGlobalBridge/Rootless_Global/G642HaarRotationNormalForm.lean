import Rootless_Global.G641HaarAdjacentAmbientRotations

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

local notation "v₀" => (PE.var TreeN.zero)
local notation "v₁" => (PE.var TreeN.one)
local notation "v₂" => (PE.var (TreeN.succ TreeN.one))
local notation "v₃" => (PE.var (TreeN.succ (TreeN.succ TreeN.one)))

theorem r174AreaSquare_cert :
    polyCheck ((v₀*v₃ + -(v₁*v₂))*(v₀*v₃ + -(v₁*v₂))+(v₀*v₂+v₁*v₃)*(v₀*v₂+v₁*v₃))
      ((v₀*v₀+v₁*v₁)*(v₂*v₂+v₃*v₃))=true := by decide +kernel

theorem r174AreaSquare_identity (a b c d : TreeR QStar) :
    (a*d + -(b*c))*(a*d + -(b*c))+(a*c+b*d)*(a*c+b*d)=(a*a+b*b)*(c*c+d*d) :=
  polyCheck_sound (lookup [a,b,c,d]) r174AreaSquare_cert

theorem r174Rotation_cancel_inverse (q x y : r173RotationCoord) (hq : r173RotationUnit q)
    (he : r173RotationMul (r173RotationInv q) x=y) : x=r173RotationMul q y := by
  calc
    x = r173RotationMul (r173RotationMul q (r173RotationInv q)) x := by
      rw [r173Rotation_mul_inv q hq,r173Rotation_mul_comm r173RotationOne x,r173Rotation_mul_one]
    _ = r173RotationMul q (r173RotationMul (r173RotationInv q) x) := r173Rotation_mul_assoc q _ _
    _ = _ := by rw [he]

theorem r174PositiveOrthogonalColumns (a b c d : TreeR QStar)
    (ha : a*a+b*b=𝟙) (hb : c*c+d*d=𝟙) (ho : a*c+b*d=𝟘)
    (hp : 𝟘 < a*d + -(b*c)) : c= -b ∧ d=a := by
  have h := r174AreaSquare_identity a b c d
  rw [ha,hb,ho,mul_zero,add_zero,one_mul] at h
  have hdet : a*d + -(b*c)=𝟙 := r171PositiveSquare_unique _ _ hp
    (TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))) (h.trans (one_mul (𝟙 : TreeR QStar)).symm)
  have hmul : r173RotationMul (r173RotationInv (a,b)) (c,d)=(𝟘,𝟙) := by
    apply Prod.ext
    · change a*c + -((-b)*d)=𝟘
      rw [neg_mul,neg_neg,ho]
    · change (-b)*c+a*d=𝟙
      rw [neg_mul,add_comm,hdet]
  have hr := r174Rotation_cancel_inverse (a,b) (c,d) (𝟘,𝟙) ha hmul
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  change c=a*𝟘 + -(b*𝟙) at h1
  change d=b*𝟘+a*𝟙 at h2
  simp only [mul_zero,mul_one,zero_add] at h1 h2
  exact ⟨h1,h2⟩

theorem r174OrientedPlaneIso_rotation (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (T : r173PlaneIso p A B A B)
    (hor : ∃ a b c d : TreeR QStar, T.forward A=r169Frame p A B a b ∧
      T.forward B=r169Frame p A B c d ∧ 𝟘 < a*d + -(b*c)) :
    ∃ q : r173RotationCoord, r173RotationUnit q ∧ ∀ x y : TreeR QStar,
      T.forward (r169Frame p A B x y)=r173RotationAction p A B q (r169Frame p A B x y) := by
  obtain ⟨a,b,c,d,hA,hB,hpos⟩ := hor
  have hAm : r171FrameMember p A B A := ⟨𝟙,𝟘,(r169Frame_first p A B).symm⟩
  have hBm : r171FrameMember p A B B := ⟨𝟘,𝟙,(r169Frame_second p A B).symm⟩
  have h1 := T.forward_pair A A hAm hAm
  have h2 := T.forward_pair B B hBm hBm
  have h3 := T.forward_pair A B hAm hBm
  have ho := (omegaHaarCompletion_pair_comm p A B).trans h.2.2
  rw [hA,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,h.1,one_mul,one_mul] at h1
  rw [hB,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,h.2.1,one_mul,one_mul] at h2
  rw [hA,hB,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,ho,one_mul,one_mul] at h3
  obtain ⟨hc,hd⟩ := r174PositiveOrthogonalColumns a b c d h1 h2 h3 hpos
  rw [hc,hd] at hB
  refine ⟨(a,b),h1,?_⟩
  intro x y
  let U := r169Frame p A B x y
  have hUm : r171FrameMember p A B U := ⟨x,y,rfl⟩
  obtain ⟨s,t,he⟩ := T.forward_mem U hUm
  obtain ⟨hx,hy⟩ := r174Frame_coord p A B h x y
  have h4 := T.forward_pair U A hUm hAm
  have h5 := T.forward_pair U B hUm hBm
  rw [he,hA,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2] at h4
  rw [he,hB,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2] at h5
  change _=omegaHaarCompletion_pair p (r169Frame p A B x y) A at h4
  change _=omegaHaarCompletion_pair p (r169Frame p A B x y) B at h5
  rw [hx,one_mul,one_mul,mul_comm s a,mul_comm t b] at h4
  rw [hy,one_mul,one_mul,mul_comm s (-b),mul_comm t a] at h5
  have hh : r173RotationMul (r173RotationInv (a,b)) (s,t)=(x,y) := by
    apply Prod.ext
    · change a*s + -((-b)*t)=x
      rw [neg_mul,neg_neg,h4]
    · exact h5
  have hst := r174Rotation_cancel_inverse (a,b) (s,t) (x,y) h1 hh
  have hsr := congrArg Prod.fst hst
  have htr := congrArg Prod.snd hst
  change s=a*x + -(b*y) at hsr
  change t=b*x+a*y at htr
  change T.forward U=r173RotationAction p A B (a,b) (r169Frame p A B x y)
  rw [he,hsr,htr,r173RotationAction_coordinates p A B (a,b) h] <;> rfl

end Rootless
end LocalStar
