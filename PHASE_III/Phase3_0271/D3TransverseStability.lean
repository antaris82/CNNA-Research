import Phase3_0271.D3ActualWaitingMean
import Phase3_0271.D3AngularWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.LinearBands CNNA.PaperEWaiting.ProfileRadius
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.TransverseStability
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

theorem positive_inverse (τ : F) (hτ : 𝟘<τ) : ∃ r : F, 𝟘<r ∧ τ*r=𝟙 := by
  obtain ⟨r,hr⟩:=exists_inv_of_apart (Or.inr hτ : RApart τ 𝟘)
  have h:=c109_pos_of_mul_pos hτ (by rw [mul_comm,hr]; exact TreeR.zero_lt_one)
  exact ⟨r,h,hr⟩

private theorem mul_le_reflect {a x y : F} (ha : 𝟘<a) (h : a*x≤a*y) : x≤y :=
  TreeR.le_of_not_lt (fun z=>TreeR.not_lt_of_le h ((mul_order a _ _ ha).2 z))

theorem tiny_cancel {u v τ r E : F} (hτ : 𝟘<τ) (hr : 𝟘≤r) (hinv : τ*r=𝟙)
    (hv : τ≤v) (h : Tiny (u*v) E) : Tiny u (r*E) := by
  have hE:=pos_of_tiny h
  have vr : 𝟘<v := TreeR.lt_of_lt_of_le hτ hv
  have hp : E≤v*(r*E) := by
    have z:=TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg hr hE) hv
    rw [mul_comm (r*E),mul_comm (r*E),← mul_assoc,hinv,one_mul] at z
    exact z
  constructor
  · have h1 := h.negate.2
    rw [← neg_mul,mul_comm] at h1
    have t:=mul_le_reflect vr (TreeR.le_trans h1 hp)
    have w:=CNNA.PaperEPrototype.ReturnStep.flip t
    rwa [neg_neg] at w
  · have t := TreeR.le_trans h.2 hp
    rw [mul_comm u v] at t
    exact mul_le_reflect vr t

theorem square_difference (x y : F) : x*x+ -(y*y)=(x+ -y)*(x+y) := by
  let A:=PE.var o
  let B:=PE.var (s o)
  exact polyCheck_sound (lookup [x,y]) (show polyCheck (A*A+ -(B*B)) ((A+ -B)*(A+B))=true from by decide +kernel)

theorem derivative_stability (x y u v R τ δ : F)
    (h1 : x*x+u*u=y*y+v*v) (hX : Tiny x R) (hY : Tiny y R)
    (hτ : 𝟘<τ) (hu : τ≤u) (hv : τ≤v) (hδ : Tiny (x+ -y) δ) :
    ∃ C : F, 𝟘≤C ∧ Tiny (u+ -v) (C*δ) := by
  obtain ⟨r,hr,hinv⟩:=positive_inverse τ hτ
  have hsum := hX.plus hY
  have hsq:=CNNA.PaperEWaiting.EarlyBox.tiny_product hδ hsum
  rw [← square_difference] at hsq
  have eq : u*u+ -(v*v)= -(x*x+ -(y*y)) := by
    have z:=congrArg (fun w : F => (w+ -(x*x))+ -(v*v)) h1
    rw [add_right_comm (x*x),add_neg_cancel,zero_add,add_right_comm (y*y),add_assoc (y*y+ -(x*x)),add_neg_cancel,add_zero] at z
    rw [neg_add,neg_neg,add_comm (-(x*x))]
    exact z
  have hdiff:=hsq.negate
  rw [← eq,square_difference] at hdiff
  have hden : τ≤u+v := by
    have z:=TreeR.add_le_add_left u (TreeR.le_trans (TreeR.le_of_lt hτ) hv)
    rw [add_zero] at z
    exact TreeR.le_trans hu z
  have hcut:=tiny_cancel hτ (TreeR.le_of_lt hr) hinv hden hdiff
  let C:=r*(R+R)
  have hR:=pos_of_tiny hX
  have hC:=r84C_mul_nonneg (TreeR.le_of_lt hr) (by
    have z:=TreeR.add_le_add hR hR
    rwa [zero_add] at z)
  have heq : r*(δ*(R+R))=C*δ := by unfold C; rw [mul_comm δ (R+R),← mul_assoc]
  rw [heq] at hcut
  exact ⟨C,hC,hcut⟩

theorem derivative_stability_uniform (R τ : F) (hR : 𝟘≤R) (hτ : 𝟘<τ) :
    ∃ C : F, 𝟘≤C ∧ ∀ x y u v δ : F,
      x*x+u*u=y*y+v*v → Tiny x R → Tiny y R → τ≤u → τ≤v → Tiny (x+ -y) δ →
      Tiny (u+ -v) (C*δ) := by
  obtain ⟨r,hr,hinv⟩:=positive_inverse τ hτ
  let C:=r*(R+R)
  have hC:=r84C_mul_nonneg (TreeR.le_of_lt hr) (by
    have z:=TreeR.add_le_add hR hR
    rwa [zero_add] at z)
  refine ⟨C,hC,?_⟩
  intro x y u v δ h1 hX hY hu hv hδ
  have hsum := hX.plus hY
  have hsq:=CNNA.PaperEWaiting.EarlyBox.tiny_product hδ hsum
  rw [← square_difference] at hsq
  have eq : u*u+ -(v*v)= -(x*x+ -(y*y)) := by
    have z:=congrArg (fun w : F => (w+ -(x*x))+ -(v*v)) h1
    rw [add_right_comm (x*x),add_neg_cancel,zero_add,add_right_comm (y*y),add_assoc (y*y+ -(x*x)),add_neg_cancel,add_zero] at z
    rw [neg_add,neg_neg,add_comm (-(x*x))]
    exact z
  have hdiff:=hsq.negate
  rw [← eq,square_difference] at hdiff
  have hden : τ≤u+v := by
    have z:=TreeR.add_le_add_left u (TreeR.le_trans (TreeR.le_of_lt hτ) hv)
    rw [add_zero] at z
    exact TreeR.le_trans hu z
  have hcut:=tiny_cancel hτ (TreeR.le_of_lt hr) hinv hden hdiff
  have heq : r*(δ*(R+R))=C*δ := by unfold C; rw [mul_comm δ (R+R),← mul_assoc]
  rw [heq] at hcut
  exact hcut

theorem derivative_same_sign (R τ : F) (hR : 𝟘≤R) (hτ : 𝟘<τ) :
    ∃ C : F, 𝟘≤C ∧ ∀ x y u v δ : F,
      x*x+u*u=y*y+v*v → Tiny x R → Tiny y R →
      ((τ≤u ∧ τ≤v) ∨ (u≤ -τ ∧ v≤ -τ)) → Tiny (x+ -y) δ →
      Tiny (u+ -v) (C*δ) := by
  obtain ⟨C,hC,h⟩:=derivative_stability_uniform R τ hR hτ
  refine ⟨C,hC,?_⟩
  intro x y u v δ h1 hX hY hs hδ
  rcases hs with z|z
  · exact h x y u v δ h1 hX hY z.1 z.2 hδ
  · have hu:=TreeR.neg_le_neg z.1
    have hv:=TreeR.neg_le_neg z.2
    rw [neg_neg] at hu hv
    have eq : x*x+(-u)*(-u)=y*y+(-v)*(-v) := by rw [neg_mul_neg,neg_mul_neg]; exact h1
    have t:=(h x y (-u) (-v) δ eq hX hY hu hv hδ).negate
    rw [neg_neg,neg_add,neg_neg] at t
    exact t


def signal (a b x y : F) : F := a*x+b*y
def slope (a b x y : F) : F := b*x+ -(a*y)

theorem rotated_norm (a b x y : F) (h : x*x+y*y=𝟙) :
    signal a b x y*signal a b x y+slope a b x y*slope a b x y=a*a+b*b := by
  let A:=PE.var o
  let B:=PE.var (s o)
  let X:=PE.var (s (s o))
  let Y:=PE.var (s (s (s o)))
  have e:=polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
    ((A*X+B*Y)*(A*X+B*Y)+(B*X+ -(A*Y))*(B*X+ -(A*Y))) ((A*A+B*B)*(X*X+Y*Y))=true from by decide +kernel)
  change signal a b x y*signal a b x y+slope a b x y*slope a b x y=(a*a+b*b)*(x*x+y*y) at e
  rwa [h,mul_one] at e

theorem coordinate_stability (a b R τ : F) (hP : 𝟘<a*a+b*b) (hR : 𝟘≤R) (hτ : 𝟘<τ) :
    ∃ C : F, 𝟘≤C ∧ ∀ x y X Y δ : F,
      x*x+y*y=𝟙 → X*X+Y*Y=𝟙 →
      Tiny (signal a b x y) R → Tiny (signal a b X Y) R →
      ((τ≤slope a b x y ∧ τ≤slope a b X Y) ∨ (slope a b x y≤ -τ ∧ slope a b X Y≤ -τ)) →
      Tiny (signal a b x y+ -(signal a b X Y)) δ →
      Tiny (x+ -X) (C*δ) ∧ Tiny (y+ -Y) (C*δ) := by
  obtain ⟨S,hS,hSt⟩:=derivative_same_sign R τ hR hτ
  let P:=a*a+b*b
  obtain ⟨r,hr,hr'⟩:=positive_inverse P hP
  let T:=absR a+absR b
  have ha0:=absR_nonneg a
  have hb0:=absR_nonneg b
  have hT:𝟘≤T:=by
    have z:=TreeR.add_le_add ha0 hb0
    rwa [zero_add] at z
  have hA : Tiny a T := by
    have h:absR a≤T:=by
      have t:=TreeR.add_le_add_left (absR a) hb0
      rwa [add_zero] at t
    have h' := flip (neg_le_absR a)
    rw [neg_neg] at h'
    exact (show Tiny a (absR a) from ⟨h',le_absR a⟩).widen h
  have hB : Tiny b T := by
    have h:absR b≤T:=by
      have t:=TreeR.add_le_add_right (absR b) ha0
      rwa [zero_add] at t
    have h' := flip (neg_le_absR b)
    rw [neg_neg] at h'
    exact (show Tiny b (absR b) from ⟨h',le_absR b⟩).widen h
  let C:=r*(T+T*S)
  have hC : 𝟘≤C:=r84C_mul_nonneg (TreeR.le_of_lt hr) (by
    have z:=TreeR.add_le_add hT (r84C_mul_nonneg hT hS)
    rwa [zero_add] at z)
  refine ⟨C,hC,?_⟩
  intro x y X Y δ hxy hXY h1 h2 hs hδ
  let ds:=signal a b x y+ -(signal a b X Y)
  let dt:=slope a b x y+ -(slope a b X Y)
  have eq:signal a b x y*signal a b x y+slope a b x y*slope a b x y=
      signal a b X Y*signal a b X Y+slope a b X Y*slope a b X Y :=
    (rotated_norm a b x y hxy).trans (rotated_norm a b X Y hXY).symm
  have hdt:=hSt _ _ _ _ δ eq h1 h2 hs hδ
  have hx := (CNNA.PaperEWaiting.EarlyBox.tiny_product hA hδ).plus
    (CNNA.PaperEWaiting.EarlyBox.tiny_product hB hdt)
  have hy := (CNNA.PaperEWaiting.EarlyBox.tiny_product hB hδ).minus
    (CNNA.PaperEWaiting.EarlyBox.tiny_product hA hdt)
  rw [← mul_assoc,← right_distrib] at hx hy
  let A:=PE.var o
  let B:=PE.var (s o)
  let U:=PE.var (s (s o))
  let V:=PE.var (s (s (s o)))
  let Xp:=PE.var (s (s (s (s o))))
  let Yp:=PE.var (s (s (s (s (s o)))))
  have e1:=polyCheck_sound (lookup [a,b,x,y,X,Y]) (show polyCheck
    (A*((A*U+B*V)+ -(A*Xp+B*Yp))+B*((B*U+ -(A*V))+ -(B*Xp+ -(A*Yp))))
    ((A*A+B*B)*(U+ -Xp))=true from by decide +kernel)
  change a*ds+b*dt=P*(x+ -X) at e1
  have e2:=polyCheck_sound (lookup [a,b,x,y,X,Y]) (show polyCheck
    (B*((A*U+B*V)+ -(A*Xp+B*Yp))+ -(A*((B*U+ -(A*V))+ -(B*Xp+ -(A*Yp)))))
    ((A*A+B*B)*(V+ -Yp))=true from by decide +kernel)
  change b*ds+ -(a*dt)=P*(y+ -Y) at e2
  rw [e1,mul_comm P] at hx
  rw [e2,mul_comm P] at hy
  have hxx:=tiny_cancel hP (TreeR.le_of_lt hr) hr' (TreeR.le_refl _) hx
  have hyy:=tiny_cancel hP (TreeR.le_of_lt hr) hr' (TreeR.le_refl _) hy
  rw [← mul_assoc] at hxx hyy
  exact ⟨hxx,hyy⟩

end CNNA.PaperEWaiting.TransverseStability
