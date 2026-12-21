import Phase3_0256.CR91d2748cFiniteTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId

namespace CNNA.TurnMirrors

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "H" => ffOutletRankReflection
local notation "Y" => r169Frame
local notation "C" => r173RotationCoord
local notation "R" => r174AmbientRotation
local notation "T" => (𝟙+𝟙)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

local notation "i₀" => PE.var o
local notation "i₁" => PE.var (s o)
local notation "i₂" => PE.var (s (s o))
local notation "i₃" => PE.var (s (s (s o)))
local notation "i₄" => PE.var (s (s (s (s o))))
local notation "i₅" => PE.var (s (s (s (s (s o)))))
local notation "i₆" => PE.var (s (s (s (s (s (s o))))))

theorem denominator (a : K) : 𝟘 < 𝟙+a ∨ 𝟘 < 𝟙 + -a := by
    have h := TreeR.add_lt_add_right (𝟙 : K) TreeR.zero_lt_one
    rw [zero_add] at h
    rcases TreeR.lt_cotrans (𝟙+a) (TreeR.lt_trans TreeR.zero_lt_one h) with hp|hm
    · exact Or.inl hp
    · have hh := TreeR.add_lt_add_right (-a) hm
      rw [add_assoc,add_neg_cancel,add_zero,add_assoc] at hh
      have hg := TreeR.add_lt_add_right (-𝟙) hh
      rw [add_neg_cancel,add_right_comm,add_neg_cancel,zero_add] at hg
      exact Or.inr hg

theorem complementary (a b k : K) (h : a*a+b*b=𝟙) (hk : k*(𝟙+a)=𝟙) :
    k*b*b = 𝟙 + -a := by
    have he : b*b = (𝟙+a)*(𝟙 + -a) := by
        have ht := congrArg (fun z => z + -(a*a)) h
        rw [add_right_comm,add_neg_cancel,zero_add] at ht
        rw [ht]
        exact polyCheck_sound (lookup [a]) (show polyCheck (PE.one + -(i₀*i₀))
            ((PE.one+i₀)*(PE.one + -i₀)) = true by decide +kernel)
    rw [mul_assoc,he,← mul_assoc,hk,one_mul]

theorem norm (a b : K) (h : a*a+b*b=𝟙) :
    (𝟙+a)*(𝟙+a) + b*b = (𝟙+a)+(𝟙+a) := by
    have he : (𝟙+a)*(𝟙+a) + b*b = 𝟙+a + ((a*a+b*b)+a) :=
        polyCheck_sound (lookup [a,b]) (show polyCheck
            ((PE.one+i₀)*(PE.one+i₀)+i₁*i₁)
            (PE.one+i₀+((i₀*i₀+i₁*i₁)+i₀)) = true by decide +kernel)
    rw [he,h]

theorem bilinear (k a b t x y c d : K) (hk : k*a=𝟙) (hb : k*b*b=t) :
    k*(a*x+b*y)*(a*c+b*d) = (a*x+b*y)*c+(b*x+t*y)*d := by
    rw [left_distrib,← mul_assoc _ a c,mul_right_comm k _ a,hk,one_mul,
        ← mul_assoc _ b d,mul_right_comm k _ b,left_distrib,← mul_assoc,← mul_assoc,
        mul_right_comm k b a,hk,one_mul,hb]

variable (p : N) (u v : V p) (h : r170OrthonormalFrame p u v)

theorem second (a b k : K) (hz : a*a+b*b=𝟙) (hk : k*(𝟙+a)=𝟙) (w z : V p) :
    B p w (H p k (Y p u v (𝟙+a) b) z) = B p w z +
       -(((𝟙+a)*B p u z + b*B p v z)*B p w u + (b*B p u z + (𝟙 + -a)*B p v z)*B p w v) := by
    rw [ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,r169Frame_pair_right,r169Frame_pair_left,
        bilinear k _ _ _ _ _ _ _ hk (complementary a b k hz hk)]

include h in
theorem certified (a b k : K) (hz : a*a+b*b=𝟙) (hk : k*(𝟙+a)=𝟙) :
    k * B p (Y p u v (𝟙+a) b) (Y p u v (𝟙+a) b) = T := by
    rw [r169Frame_pair p u v 𝟙 𝟙 h.1 h.2.1 h.2.2,one_mul,one_mul,norm a b hz,
        left_distrib,hk]

theorem target (q : C) (w z : V p) :
    B p w (R p u v q z) =
    B p w z + -(B p u z * B p w u + B p v z * B p w v) +
      ((q.1*B p u z + -(q.2*B p v z))*B p w u + (q.2*B p u z + q.1*B p v z)*B p w v) := by
    simp only [r174AmbientRotation,r174PlaneComplement,r174PlaneProjection,r173RotationAction,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        r169Frame_pair_right,omegaHaarCompletion_pair_comm p z u,omegaHaarCompletion_pair_comm p z v]

theorem plus (a b x y c d z : K) :
    z + -(x*c+y*d) + ((a*x + -(b*y))*c + (b*x+a*y)*d) =
    z + -(T*x*c) + -(((𝟙+a)*(-x)+b*y)*c+(b*(-x)+(𝟙 + -a)*y)*d) :=
    polyCheck_sound (lookup [a,b,x,y,c,d,z]) (show polyCheck
        (i₆ + -(i₂*i₄+i₃*i₅) + ((i₀*i₂ + -(i₁*i₃))*i₄ + (i₁*i₂+i₀*i₃)*i₅))
        (i₆ + -((PE.one+PE.one)*i₂*i₄) + -(((PE.one+i₀)*(-i₂)+i₁*i₃)*i₄+
        (i₁*(-i₂)+(PE.one + -i₀)*i₃)*i₅)) = true by decide +kernel)

theorem minus (a b x y c d z : K) :
    z + -(x*c+y*d) + ((a*x + -(b*y))*c + (b*x+a*y)*d) =
    z + -(T*y*d) + -(((𝟙 + -a)*x+(-b)*(-y))*c+((-b)*x+(𝟙 + -(-a))*(-y))*d) :=
    polyCheck_sound (lookup [a,b,x,y,c,d,z]) (show polyCheck
        (i₆ + -(i₂*i₄+i₃*i₅) + ((i₀*i₂ + -(i₁*i₃))*i₄ + (i₁*i₂+i₀*i₃)*i₅))
        (i₆ + -((PE.one+PE.one)*i₃*i₅) + -(((PE.one + -i₀)*i₂+(-i₁)*(-i₃))*i₄+
        ((-i₁)*i₂+(PE.one + -(-i₀))*(-i₃))*i₅)) = true by decide +kernel)

theorem first (u w z : V p) : B p w (H p T u z) = B p w z + -(T*B p u z*B p w u) := by
    rw [ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right]

include h in
theorem factor (q : C) (hq : r173RotationUnit q) :
    ∃ (x y : V p) (a b : K), a * B p x x = T ∧ b * B p y y = T ∧
        ∀ z, R p u v q z = H p b y (H p a x z) := by
    rcases denominator q.1 with hpos | hneg
    · obtain ⟨k,hk⟩ := TreeR.exists_inv_of_apart (Or.inr hpos : RApart (𝟙+q.1) 𝟘)
      rw [mul_comm] at hk
      have hu : T * B p u u = T := by rw [h.1,mul_one]
      refine ⟨u,Y p u v (𝟙+q.1) q.2,T,k,hu,certified p u v h q.1 q.2 k hq hk,fun z => ?_⟩
      apply omegaHaarCompletion_pair_ext
      intro w
      have hv : B p v (H p T u z) = B p v z := by
          rw [first,h.2.2,mul_zero,neg_zero,add_zero]
      rw [target,second p u v q.1 q.2 k hq hk,ff_outlet_rank_flip p T u z hu,hv,first,plus]
    · obtain ⟨k,hk⟩ := TreeR.exists_inv_of_apart (Or.inr hneg : RApart (𝟙 + -q.1) 𝟘)
      rw [mul_comm] at hk
      have hv : T * B p v v = T := by rw [h.2.1,mul_one]
      have hq' : (-q.1)*(-q.1)+(-q.2)*(-q.2)=𝟙 := by
          rw [neg_mul_neg,neg_mul_neg]
          exact hq
      refine ⟨v,Y p u v (𝟙 + -q.1) (-q.2),T,k,hv,
          certified p u v h _ _ k hq' hk,fun z => ?_⟩
      apply omegaHaarCompletion_pair_ext
      intro w
      have hu : B p u (H p T v z) = B p u z := by
          rw [first,omegaHaarCompletion_pair_comm p u v,h.2.2,mul_zero,neg_zero,add_zero]
      rw [target,second p u v _ _ k hq' hk,ff_outlet_rank_flip p T v z hv,hu,first,minus]

include h in
theorem factor_energy (q : C) (hq : r173RotationUnit q) :
    ∃ (x y : V p) (a b : K), a * E p x = omegaRealTwo ∧ b * E p y = omegaRealTwo ∧
        ∀ z, R p u v q z = H p b y (H p a x z) := by
    obtain ⟨x,y,a,b,hx,hy,hz⟩ := factor p u v h q hq
    rw [omegaHaarCompletion_pair_self] at hx hy
    exact ⟨x,y,a,b,hx,hy,hz⟩

end CNNA.TurnMirrors
