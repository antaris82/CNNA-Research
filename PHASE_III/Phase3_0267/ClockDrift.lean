import Phase3_0267.TwoScales

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling LocalStar.Rootless.PortBridge
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "G" => ffDRPRecordGain apparatus u
local notation "M" => r173RotationMul

private theorem twice_add (k t : TreeN) :
    k+t+(k+t) = k+k+(t+t) := by
  rw [TreeN.add_assoc,← TreeN.add_assoc t k t,TreeN.add_comm t k,
      TreeN.add_assoc k t t,← TreeN.add_assoc]

private theorem symmetric_poly (g x y c d : F) :
    (g+g)*(y*c+x*d) + -((g+g)*(y*c+x*(-d))) =
      ((d+d)+(d+d))*(g*x) := by
  let A := PE.var o
  let B := PE.var u
  let C := PE.var (s u)
  let D := PE.var (s (s u))
  let E := PE.var (s (s (s u)))
  exact polyCheck_sound (lookup [g,x,y,c,d])
    (show polyCheck ((A+A)*(C*D+B*E) + -((A+A)*(C*D+B*(-E))))
      (((E+E)+(E+E))*(A*B)) = true from by decide +kernel)

theorem symmetric_lag (p : N) (k t n m j : TreeN) :
    contrast p (k+t+t) m + -contrast p k n =
    (((z (t+t)).2+(z (t+t)).2)+((z (t+t)).2+(z (t+t)).2)) *
      -clockRead p (k+t) j := by
  let b := z (t+t)
  let q := z (k+t+(k+t))
  have hq : q = M (z (k+k)) b := by
    unfold q b
    rw [twice_add,orbit_add]
  have hu : r173RotationUnit b := phase_unit apparatus.out (t+t)
  have hl : z (k+k) = M q (r173RotationInv b) := by
    rw [hq,r173Rotation_mul_assoc,r173Rotation_mul_inv b hu,r173Rotation_mul_one]
  have hr : z (k+t+t+(k+t+t)) = M q b := by
    unfold q b
    rw [twice_add,orbit_add]
  rw [(clock_quadratures p (k+t+t) m).1,(clock_quadratures p k n).1,
    (clock_quadratures p (k+t) j).2,neg_neg,hr,hl]
  exact symmetric_poly G q.1 q.2 b.1 b.2

private theorem scale_poly (a b x : F) :
    (((b*a+a*b)+(b*a+a*b))+((b*a+a*b)+(b*a+a*b)))*x =
    (a+a)*(((b+b)+(b+b))*x) := by
  let A := PE.var o
  let B := PE.var u
  let X := PE.var (s u)
  exact polyCheck_sound (lookup [a,b,x])
    (show polyCheck ((((B*A+A*B)+(B*A+A*B))+((B*A+A*B)+(B*A+A*B)))*X)
      ((A+A)*(((B+B)+(B+B))*X)) = true from by decide +kernel)

theorem symmetric_double (p : N) (k n m j : TreeN) :
    contrast p ((k+u+u)+u+u) m + -contrast p k n =
      ((z (u+u)).1+(z (u+u)).1) *
        (contrast p (k+u+u+u) m + -contrast p (k+u) n) := by
  have h₁ := symmetric_lag p (k+u) u n m j
  have h₂ := symmetric_lag p k (u+u) n m j
  rw [← TreeN.add_assoc,← TreeN.add_assoc,← TreeN.add_assoc] at h₂
  rw [h₂,h₁]
  rw [TreeN.add_assoc (u+u) u u,orbit_add (u+u) (u+u)]
  exact scale_poly (z (u+u)).1 (z (u+u)).2 (-clockRead p (k+u+u) j)

private theorem drift_poly (x d t₁ t₂ t₃ t₄ a : F) :
    (t₄ + -t₁)*(x+d*(t₃ + -t₂)) +
      -((t₃ + -t₂)*(a*x+d*(t₄ + -t₁))) =
      ((t₄ + -t₁) + -(a*(t₃ + -t₂)))*x := by
  let X := PE.var o
  let D := PE.var u
  let T := PE.var (s u)
  let U := PE.var (s (s u))
  let V := PE.var (s (s (s u)))
  let W := PE.var (s (s (s (s u))))
  let A := PE.var (s (s (s (s (s u)))))
  exact polyCheck_sound (lookup [x,d,t₁,t₂,t₃,t₄,a])
    (show polyCheck ((W + -T)*(X+D*(V + -U)) + -((V + -U)*(A*X+D*(W + -T))))
      (((W + -T) + -(A*(V + -U)))*X) = true from by decide +kernel)

theorem affine_drift (p : N) (k n m j : TreeN) (b d t₁ t₂ t₃ t₄ : F) :
    let x₁ := contrast p k n+b+d*t₁
    let x₂ := contrast p (k+u) n+b+d*t₂
    let x₃ := contrast p (k+u+u+u) m+b+d*t₃
    let x₄ := contrast p ((k+u+u)+u+u) m+b+d*t₄
    let a := (z (u+u)).1+(z (u+u)).1
    (t₄ + -t₁)*(x₃ + -x₂) + -((t₃ + -t₂)*(x₄ + -x₁)) =
      ((t₄ + -t₁) + -(a*(t₃ + -t₂))) *
        (contrast p (k+u+u+u) m + -contrast p (k+u) n) := by
  dsimp only
  have offset (v w b d t q : F) :
      v+b+d*t + -(w+b+d*q) = (v + -w)+d*(t + -q) := by
    rw [neg_add,neg_add,add_add_add_comm,← mul_neg,← left_distrib,
        add_add_add_comm v b (-w) (-b),add_neg_cancel,add_zero]
  rw [offset,offset,symmetric_double p k n m j]
  exact drift_poly _ d t₁ t₂ t₃ t₄ _

theorem outer_factor :
    (z (u+u)).1+(z (u+u)).1 = ofQ quarterQ := by
  rw [same_rotor]
  change cl104A o+cl104A o = _
  rw [binary_channels.1,← ofQ_add]
  have h : halfPower (s (s u))+halfPower (s (s u)) = quarterQ := eps_succ_add (s u)
  rw [h]

theorem drift_factor_pos (w₁ w₂ : F) (h₁ : 𝟘 < w₁) (h₂ : w₁ < w₂) :
    𝟘 < w₂ + -(((z (u+u)).1+(z (u+u)).1)*w₁) := by
  rw [outer_factor]
  have hq : ofQ quarterQ < (𝟙 : F) := by
    rw [← ofQ_one]
    exact ofQ_lt_ofQ quarter_lt_one
  have h := TreeR.mul_lt_mul_of_pos_left h₁ hq
  rw [mul_one,mul_comm w₁] at h
  have h' := TreeR.add_lt_add_right (-(ofQ quarterQ*w₁)) (TreeR.lt_trans h h₂)
  rwa [add_neg_cancel] at h'

theorem affine_unique (p : N) (k n m j : TreeN) (b d t₁ t₂ t₃ t₄ q : F)
    (h₁ : 𝟘 < t₃ + -t₂) (h₂ : t₃ + -t₂ < t₄ + -t₁) :
    let x₁ := contrast p k n+b+d*t₁
    let x₂ := contrast p (k+u) n+b+d*t₂
    let x₃ := contrast p (k+u+u+u) m+b+d*t₃
    let x₄ := contrast p ((k+u+u)+u+u) m+b+d*t₄
    let a := (z (u+u)).1+(z (u+u)).1
    let v := ((z (u+u)).2+(z (u+u)).2)+((z (u+u)).2+(z (u+u)).2)
    (t₄ + -t₁)*(x₃ + -x₂) + -((t₃ + -t₂)*(x₄ + -x₁)) =
      ((t₄ + -t₁) + -(a*(t₃ + -t₂))) * (v * -q) ↔
        q = clockRead p (k+u+u) j := by
  dsimp only
  rw [affine_drift p k n m j b d t₁ t₂ t₃ t₄,symmetric_lag p (k+u) u n m j]
  have hp := drift_factor_pos _ _ h₁ h₂
  have hne : (t₄ + -t₁) + -(((z (u+u)).1+(z (u+u)).1)*(t₃ + -t₂)) ≠ 𝟘 := by
    intro e
    rw [e] at hp
    exact TreeR.lt_irrefl _ hp
  let v := (z (u+u)).2+(z (u+u)).2
  have hv : v ≠ 𝟘 := observable_lag o
  have hvv : v+v ≠ 𝟘 := by
    intro e
    have h := congrArg (fun x : F => x*c109Half) e
    change (v+v)*c109Half = 𝟘*c109Half at h
    rw [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at h
    exact hv h
  constructor
  · intro he
    have h := TreeR.mul_left_cancel_of_ne hne he
    have hh := TreeR.mul_left_cancel_of_ne hvv h
    have ht := congrArg Neg.neg hh
    rw [neg_neg,neg_neg] at ht
    exact ht.symm
  · intro he
    rw [he]

end CNNA.PaperETemporal
