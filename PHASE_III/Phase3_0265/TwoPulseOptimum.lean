import Phase3_0265.DurationBound
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ContactTreeN

namespace CNNA.TwoPulseOptimum

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "two" => (𝟙+𝟙 : F)
local notation "four" => (two+two)
local notation "M" => r173RotationMul

def equalPulse : F := r84C_sqrtR two + -𝟙

theorem equal_nonneg : 𝟘 ≤ equalPulse := by
    let r := r84C_sqrtR two
    have hr := r84C_sqrtR_nonneg two
    have hs := r84C_sqrtR_square two omegaRealTwo_nonneg
    have h : (𝟙 : F) ≤ r := by
        apply TreeR.le_of_not_lt
        intro hlt
        have hh := TreeR.mul_le_mul_of_nonneg_left hr (TreeR.le_of_lt hlt)
        rw [mul_one,hs] at hh
        have hp := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
        rw [zero_add] at hp
        exact TreeR.not_lt_of_le hh (TreeR.lt_trans hlt hp)
    change 𝟘 ≤ r + -𝟙
    rw [TreeR.le_def,neg_zero,add_zero]
    exact h

theorem equal_relation : equalPulse*equalPulse + (equalPulse+equalPulse) = 𝟙 := by
    let r := r84C_sqrtR two
    have h : (r+ -𝟙)*(r+ -𝟙)+((r+ -𝟙)+(r+ -𝟙)) = r*r + -𝟙 := by
        let X := PE.var o
        exact fast_sound (lookup [r]) (show fastCheck
            ((X+ -PE.one)*(X+ -PE.one)+((X+ -PE.one)+(X+ -PE.one)))
            (X*X+ -PE.one) = true from by decide +kernel)
    change (r+ -𝟙)*(r+ -𝟙)+((r+ -𝟙)+(r+ -𝟙)) = 𝟙
    rw [h,r84C_sqrtR_square two omegaRealTwo_nonneg,add_assoc,add_neg_cancel,add_zero]

private theorem numerator (u v : F) :
    (M (turn v) (turn u)).2 * (denominator u*denominator v) =
        (v+v)*(𝟙+ -(u*u))+(𝟙+ -(v*v))*(u+u) := by
    unfold turn
    dsimp only [r173RotationMul]
    have h : ((v+v)*recip v*((𝟙+ -(u*u))*recip u)+
              (𝟙+ -(v*v))*recip v*((u+u)*recip u))*(denominator u*denominator v) =
      ((v+v)*(𝟙+ -(u*u))+(𝟙+ -(v*v))*(u+u))*((denominator u*recip u)*(denominator v*recip v)) := by
        let U := PE.var o
        let V := PE.var (s o)
        let R := PE.var (s (s o))
        let S := PE.var (s (s (s o)))
        let D := PE.var (s (s (s (s o))))
        let E := PE.var (s (s (s (s (s o)))))
        exact fast_sound (lookup [u,v,recip u,recip v,denominator u,denominator v]) (show fastCheck
          (((V+V)*S*((PE.one+ -(U*U))*R)+(PE.one+ -(V*V))*S*((U+U)*R))*(D*E))
          (((V+V)*(PE.one+ -(U*U))+(PE.one+ -(V*V))*(U+U))*((D*R)*(E*S))) = true from by decide +kernel)
    rw [h,recip_spec,recip_spec,one_mul,mul_one]

private theorem defect (u v : F) :
    (u+v+ -(𝟙+ -(u*v)))*(u+v+ -(𝟙+ -(u*v))) =
    denominator u*denominator v + -((v+v)*(𝟙+ -(u*u))+(𝟙+ -(v*v))*(u+u)) := by
    unfold denominator
    let U := PE.var o
    let V := PE.var (s o)
    exact fast_sound (lookup [u,v]) (show fastCheck
      ((U+V+ -(PE.one+ -(U*V)))*(U+V+ -(PE.one+ -(U*V))))
      ((PE.one+U*U)*(PE.one+V*V)+ -((V+V)*(PE.one+ -(U*U))+(PE.one+ -(V*V))*(U+U))) = true from by decide +kernel)

theorem quarter_relation (u v : F) (h : (M (turn v) (turn u)).2 = 𝟙) :
    u*v+(u+v) = 𝟙 := by
    have hh := numerator u v
    rw [h,one_mul] at hh
    have hd := defect u v
    rw [← hh,add_neg_cancel] at hd
    have hz : u+v+ -(𝟙+ -(u*v)) = 𝟘 :=
        TreeR.eq_of_not_not_eq fun hne => TreeR.mul_ne_zero' hne hne hd
    have hh : u+v+ -(𝟙+ -(u*v)) = u*v+(u+v)+ -𝟙 := by
        let U := PE.var o
        let V := PE.var (s o)
        exact fast_sound (lookup [u,v]) (show fastCheck
            (U+V+ -(PE.one+ -(U*V))) (U*V+(U+V)+ -PE.one) = true from by decide +kernel)
    rw [hh] at hz
    exact CRing.eq_of_add_neg_eq_zero hz

private theorem gap_square (u v a : F) (h : u*v+(u+v)=𝟙) (ha : a*a+(a+a)=𝟙) :
    (u+ -v)*(u+ -v) = (u+v+ -(a+a))*(u+v+(a+a)+four) := by
    have hh : (u+ -v)*(u+ -v) = (u+v+ -(a+a))*(u+v+(a+a)+four) + four*((a*a+(a+a))+ -(u*v+(u+v))) := by
        let U := PE.var o
        let V := PE.var (s o)
        let A := PE.var (s (s o))
        let T := PE.one+PE.one
        let R := T+T
        exact fast_sound (lookup [u,v,a]) (show fastCheck
            ((U+ -V)*(U+ -V))
            ((U+V+ -(A+A))*(U+V+(A+A)+R)+R*((A*A+(A+A))+ -(U*V+(U+V)))) = true from by decide +kernel)
    rwa [ha,h,add_neg_cancel,mul_zero,add_zero] at hh

private theorem energy_gap (u v a : F) (h : u*v+(u+v)=𝟙) (ha : a*a+(a+a)=𝟙) :
    u*u+v*v+ -(a*a+a*a) = (u+v+ -(a+a))*(u+v+(a+a)+two) := by
    have hh : u*u+v*v+ -(a*a+a*a) = (u+v+ -(a+a))*(u+v+(a+a)+two) + two*((a*a+(a+a))+ -(u*v+(u+v))) := by
        let U := PE.var o
        let V := PE.var (s o)
        let A := PE.var (s (s o))
        let T := PE.one+PE.one
        exact fast_sound (lookup [u,v,a]) (show fastCheck
          (U*U+V*V+ -(A*A+A*A))
          ((U+V+ -(A+A))*(U+V+(A+A)+T)+T*((A*A+(A+A))+ -(U*V+(U+V)))) = true from by decide +kernel)
    rwa [ha,h,add_neg_cancel,mul_zero,add_zero] at hh

theorem minimum (u v : F) (hu : 𝟘 ≤ u) (hv : 𝟘 ≤ v)
    (h : (M (turn v) (turn u)).2 = 𝟙) :
    equalPulse*equalPulse+equalPulse*equalPulse ≤ u*u+v*v := by
    let a := equalPulse
    have he := quarter_relation u v h
    have ha := equal_nonneg
    have hn : (𝟘:F) ≤ u+v+(a+a) := c109_add_nonneg (c109_add_nonneg hu hv) (c109_add_nonneg ha ha)
    have ht : (𝟘:F) < two := by
        have hh := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
        rw [zero_add] at hh
        exact TreeR.lt_trans TreeR.zero_lt_one hh
    have hf : (𝟘:F) < four := by
        have hh := TreeR.add_lt_add_right two ht
        rw [zero_add] at hh
        exact TreeR.lt_trans ht hh
    have hp : (𝟘:F) < u+v+(a+a)+four := by
        have hh := TreeR.add_le_add_right four hn
        rw [zero_add] at hh
        exact TreeR.lt_of_lt_of_le hf hh
    have hg : a+a ≤ u+v := by
        apply TreeR.le_of_not_lt
        intro hlt
        have hh := TreeR.add_lt_add_right (-(a+a)) hlt
        rw [add_neg_cancel] at hh
        have hh := TreeR.mul_lt_mul_of_pos_left hp hh
        rw [mul_zero,mul_comm (u+v+(a+a)+four),← gap_square u v a he equal_relation] at hh
        exact TreeR.not_lt_of_le (omegaReal_square_nonneg (u+ -v)) hh
    rw [TreeR.le_def,energy_gap u v a he equal_relation]
    apply (TreeR.nonneg_iff _).1
    exact r84C_mul_nonneg (by rw [TreeR.le_def,neg_zero,add_zero];exact hg) (c109_add_nonneg hn omegaRealTwo_nonneg)

theorem attained : (M (turn equalPulse) (turn equalPulse)).2 = 𝟙 := by
    let a := equalPulse
    have h : 𝟙 + -(a*a) = a+a := by
        have hh := congrArg (fun x : F => -(a*a)+x) equal_relation
        rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(a*a))] at hh
        exact hh.symm
    have he : (turn a).1 = (turn a).2 := by unfold turn;rw [h]
    have hn := turn_unit a
    change (turn a).1*(turn a).1+(turn a).2*(turn a).2 = 𝟙 at hn
    unfold r173RotationMul
    dsimp only
    rw [he] at hn ⊢
    exact hn

local notation "n₂" => s (s o)

variable (p : OmegaNode o) (c : CNNA.SixArm.Site) (b d : TreeN)

theorem terminal (f : TreeN → F) :
    CNNA.DurationBound.state p c b d f n₂ n₂ = M (turn (f (s o))) (turn (f o)) := by
    rw [CNNA.DurationBound.state_step p c b d f n₂ (s o) (by decide +kernel),
        CNNA.DurationBound.state_step p c b d f n₂ o (by decide +kernel),
        CNNA.DurationBound.state_zero,r173Rotation_mul_one]

theorem train_price (f : TreeN → F) :
    omegaHaarCompletion_energy p (CNNA.WeakTrain.train p c d f n₂) = f o*f o+f (s o)*f (s o) := by
    rw [CNNA.WeakTrain.price,CNNA.WeakTrain.price]
    change f (s o)*f (s o)+(f o*f o+omegaHaarCompletion_energy p (omegaHaarCompletion_zero p)) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,add_zero,add_comm]

theorem native_minimum (f : TreeN → F) (h₀ : 𝟘 ≤ f o) (h₁ : 𝟘 ≤ f (s o))
    (h : (CNNA.DurationBound.state p c b d f n₂ n₂).2 = 𝟙) :
    equalPulse*equalPulse+equalPulse*equalPulse ≤
        omegaHaarCompletion_energy p (CNNA.WeakTrain.train p c d f n₂) := by
    rw [terminal] at h
    rw [train_price]
    exact minimum (f o) (f (s o)) h₀ h₁ h

theorem native_attained :
    let f := fun _ : TreeN => equalPulse
    (CNNA.DurationBound.state p c b d f n₂ n₂).2 = 𝟙 ∧
        omegaHaarCompletion_energy p (CNNA.WeakTrain.train p c d f n₂) =
        equalPulse*equalPulse+equalPulse*equalPulse := by
    dsimp only
    rw [terminal,train_price]
    exact ⟨attained,rfl⟩

end CNNA.TwoPulseOptimum
