import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.MovingSupport

namespace CNNA.GramThree

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r171FrameMember
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def minor (a b c d : K) := a*d + -(b*c)

def det (a b c d e f g h i : K) :=
    a*minor e f h i + d*minor h i b c + g*minor b c e f

theorem factor (a b c d x y u v : K) :
    minor (a*x+b*y) (a*u+b*v) (c*x+d*y) (c*u+d*v) = minor a b c d * minor x u y v := by
    let A := PE.var o
    let C₁ := PE.var (s o)
    let G := PE.var (s (s o))
    let H := PE.var (s (s (s o)))
    let X := PE.var (s (s (s (s o))))
    let Y := PE.var (s (s (s (s (s o)))))
    let U₁ := PE.var (s (s (s (s (s (s o))))))
    let W := PE.var (s (s (s (s (s (s (s o)))))))
    exact polyCheck_sound (lookup [a,b,c,d,x,y,u,v]) (show polyCheck
        ((A*X+C₁*Y)*(G*U₁+H*W)+-((A*U₁+C₁*W)*(G*X+H*Y)))
        ((A*H+-(C₁*G))*(X*W+-(U₁*Y))) = true from by decide +kernel)

theorem dependence (a b c d e f x y : K) :
    (a*x+b*y)*minor c d e f + (c*x+d*y)*minor e f a b + (e*x+f*y)*minor a b c d = 𝟘 := by
    let A := PE.var o
    let C₁ := PE.var (s o)
    let G := PE.var (s (s o))
    let H := PE.var (s (s (s o)))
    let I := PE.var (s (s (s (s o))))
    let J := PE.var (s (s (s (s (s o)))))
    let X := PE.var (s (s (s (s (s (s o))))))
    let Y := PE.var (s (s (s (s (s (s (s o)))))))
    exact polyCheck_sound (lookup [a,b,c,d,e,f,x,y]) (show polyCheck
        ((A*X+C₁*Y)*(G*J+-(H*I))+(G*X+H*Y)*(I*C₁+-(J*A))+(I*X+J*Y)*(A*H+-(C₁*G)))
        PE.zero = true from by decide +kernel)

theorem deficient (a b c d e f x y u v w z : K) :
    det (a*x+b*y) (a*u+b*v) (a*w+b*z) (c*x+d*y) (c*u+d*v) (c*w+d*z)
        (e*x+f*y) (e*u+f*v) (e*w+f*z) = 𝟘 := by
    rw [det,factor,factor,factor,← mul_assoc,← mul_assoc,← mul_assoc,
        ← right_distrib,← right_distrib,dependence,zero_mul]

variable (p : N)

def matrix (x y z u v w : V p) :=
    det (B p x u) (B p x v) (B p x w) (B p y u) (B p y v) (B p y w)
        (B p z u) (B p z v) (B p z w)

theorem common (x y z u v w : V p)
    (h : ∃ L T, U p L T x ∧ U p L T y ∧ U p L T z) :
    matrix p x y z u v w = 𝟘 := by
    obtain ⟨L,T,⟨a,b,rfl⟩,⟨c,d,rfl⟩,⟨e,f,rfl⟩⟩ := h
    simp only [matrix,r169Frame_pair_left]
    exact deficient _ _ _ _ _ _ _ _ _ _ _ _

theorem unit_det : det 𝟙 𝟘 𝟘 𝟘 𝟙 𝟘 𝟘 𝟘 𝟙 = 𝟙 := by
    simp only [det,minor,zero_mul,one_mul,neg_zero,add_zero]

theorem minor_limit {a b c d : TreeN → K} {A D X Y : K}
    (ha : ConvergesTo a A) (hb : ConvergesTo b D) (hc : ConvergesTo c X) (hd : ConvergesTo d Y) :
    ConvergesTo (fun n => minor (a n) (b n) (c n) (d n)) (minor A D X Y) :=
    TreeR.converges_add (TreeR.converges_mul ha hd) (TreeR.converges_neg (TreeR.converges_mul hb hc))

theorem det_limit {a b c d e f g h i : TreeN → K} {A D X Y E F G H I : K}
    (ha : ConvergesTo a A) (hb : ConvergesTo b D) (hc : ConvergesTo c X) (hd : ConvergesTo d Y)
    (he : ConvergesTo e E) (hf : ConvergesTo f F) (hg : ConvergesTo g G) (hh : ConvergesTo h H)
    (hi : ConvergesTo i I) :
    ConvergesTo (fun n => det (a n) (b n) (c n) (d n) (e n) (f n) (g n) (h n) (i n))
        (det A D X Y E F G H I) :=
    TreeR.converges_add (TreeR.converges_add
        (TreeR.converges_mul ha (minor_limit he hf hh hi))
        (TreeR.converges_mul hd (minor_limit hh hi hb hc)))
        (TreeR.converges_mul hg (minor_limit hb hc he hf))

local notation "u" => s o
local notation "w" => s (s o)

def volume (z : TreeN → V p) := matrix p (z o) (z u) (z w) (z o) (z u) (z w)

def samePlane (f : TreeN → TreeN → V p) :=
    ∀ n, ∃ L T, U p L T (f n o) ∧ U p L T (f n u) ∧ U p L T (f n w)

def gain (f g : TreeN → TreeN → V p) (z : TreeN → V p) :=
    ∀ i j, ConvergesTo (fun n => B p (f n i) (g n j)) (B p (z i) (z j))

theorem necessary (f g : TreeN → TreeN → V p) (z : TreeN → V p)
    (hf : samePlane p f) (hg : gain p f g z) : volume p z = 𝟘 := by
    have hh := det_limit (hg o o) (hg o u) (hg o w) (hg u o) (hg u u) (hg u w)
        (hg w o) (hg w u) (hg w w)
    have h₀ : (fun n => matrix p (f n o) (f n u) (f n w) (g n o) (g n u) (g n w)) =
        fun _ => 𝟘 := funext (fun n => common p _ _ _ _ _ _ (hf n))
    change ConvergesTo (fun n => matrix p (f n o) (f n u) (f n w) (g n o) (g n u) (g n w))
        (volume p z) at hh
    rw [h₀] at hh
    exact TreeR.limit_unique hh (omegaRealConverges_constant 𝟘)

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)

def pulse (i : TreeN) := write p c i (𝟙,𝟘)

local notation "X" => pulse p c
local notation "r" => (cl104A b * cl104A b)
local notation "J" => Joint p c b t weak

theorem pulse_step (i : TreeN) : MemoryLaw.drive p c b t weak (X i) = X (s i) :=
    MemoryLaw.fly p c b t weak i _

theorem pulse_inside (ht : (𝟙+r)*t=𝟙) (i : TreeN) : J (X i) :=
    (SingleOrbit.joint_iff p c b t weak _).mpr (OrbitShift.inside p c b t weak ht i o _)

theorem pulse_unit (i : TreeN) : B p (X i) (X i) = 𝟙 := by
    simp only [pulse,gram,one_mul,zero_mul,add_zero]

theorem pulse_cross (i j : TreeN) (h : i ≠ j) : B p (X i) (X j) = 𝟘 :=
    cross_time p c h _ _

theorem pulse_volume : volume p X = 𝟙 := by
    have a : o ≠ u := fun h => nomatch h
    have d : o ≠ w := fun h => nomatch h
    have e : u ≠ w := fun h => nomatch h
    rw [volume,matrix,pulse_unit,pulse_unit,pulse_unit,
        pulse_cross p c o u a,pulse_cross p c o w d,pulse_cross p c u o a.symm,
        pulse_cross p c u w e,pulse_cross p c w o d.symm,pulse_cross p c w u e.symm,unit_det]

theorem no_pulses (f g : TreeN → TreeN → V p) (hf : samePlane p f) : ¬ gain p f g X := by
    intro hg
    exact TreeR.zero_ne_one ((necessary p f g X hf hg).symm.trans (pulse_volume p c))

def planar (f : TreeN → V p → V p) :=
    ∀ n, ∃ L T, ∀ x, J x → U p L T (f n x)

def represents (f g : TreeN → V p → V p) :=
    ∀ x y, J x → J y → ConvergesTo (fun n => B p (f n x) (g n y)) (B p x y)

theorem no_joint (ht : (𝟙+r)*t=𝟙) (f g : TreeN → V p → V p) (hf : planar p c b t weak f) :
    ¬ represents p c b t weak f g := by
    intro h
    apply no_pulses p c (fun n i => f n (X i)) (fun n i => g n (X i))
    · intro n
      obtain ⟨L,T,hs⟩ := hf n
      exact ⟨L,T,hs _ (pulse_inside p c b t weak ht o),
          hs _ (pulse_inside p c b t weak ht u),hs _ (pulse_inside p c b t weak ht w)⟩
    · exact fun i j => h _ _ (pulse_inside p c b t weak ht i) (pulse_inside p c b t weak ht j)

theorem no_marked_joint (ht : (𝟙+r)*t=𝟙) (f : TreeN → V p → V p)
    (hm : ∀ n, ∃ v k m, ∀ x, J x → r173MarkingMember p v k m (f n x)) :
    ¬ represents p c b t weak f f := by
    apply no_joint p c b t weak ht f f
    intro n
    obtain ⟨v,k,m,h⟩ := hm n
    exact ⟨r173MarkingA p v k m,r173MarkingB p v k m,h⟩

theorem three_only (x y z : TreeN → V p)
    (h : ∀ n, ∃ L T, U p L T (x n) ∧ U p L T (y n) ∧ U p L T (z n))
    (hxx : ConvergesTo (fun n => B p (x n) (x n)) 𝟙)
    (hyy : ConvergesTo (fun n => B p (y n) (y n)) 𝟙)
    (hzz : ConvergesTo (fun n => B p (z n) (z n)) 𝟙)
    (hxy : ConvergesTo (fun n => B p (x n) (y n)) 𝟘)
    (hxz : ConvergesTo (fun n => B p (x n) (z n)) 𝟘)
    (hyz : ConvergesTo (fun n => B p (y n) (z n)) 𝟘) : False := by
    have symm (a b : TreeN → V p) (e : ConvergesTo (fun n => B p (a n) (b n)) 𝟘) :
        ConvergesTo (fun n => B p (b n) (a n)) 𝟘 := by
        have h₀ : (fun n => B p (b n) (a n)) = fun n => B p (a n) (b n) :=
            funext (fun n => omegaHaarCompletion_pair_comm _ _ _)
        rw [h₀]
        exact e
    have hd := det_limit hxx hxy hxz (symm x y hxy) hyy hyz (symm x z hxz) (symm y z hyz) hzz
    have h₀ : (fun n => matrix p (x n) (y n) (z n) (x n) (y n) (z n)) =
        fun _ => 𝟘 := funext (fun n => common p _ _ _ _ _ _ (h n))
    rw [unit_det] at hd
    change ConvergesTo (fun n => matrix p (x n) (y n) (z n) (x n) (y n) (z n)) 𝟙 at hd
    rw [h₀] at hd
    exact TreeR.zero_ne_one (TreeR.limit_unique (omegaRealConverges_constant 𝟘) hd)

open CNNA.MemoryGeometry CNNA.FeedbackLaw CNNA.MemoryLaw

local notation "κ" => (t*(cl104A b + cl104A b))
def overlap := if weak then κ else (𝟙 : K)
local notation "μ" => overlap b t weak
local notation "M" => ray p c b t
variable (first : Bool)
local notation "Y" => evolve p c b t weak first

theorem origin (ht : (𝟙+r)*t=𝟙) (i : TreeN) :
    B p (Y o) (Y i) = cl104Pow r i * (if first = orders weak first i then 𝟙 else κ) := by
    change B p (M first) (Y i) = _
    rw [unrolled p c b t ht,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        silent,add_zero,ray_gram p c b t ht]

theorem lag_one (ht : (𝟙+r)*t=𝟙) : B p (Y o) (Y u) = r*μ := by
    rw [origin p c b t weak first ht,cl104_pow_succ,cl104_pow_zero,mul_one]
    cases first <;> cases weak <;> rfl

theorem lag_two (ht : (𝟙+r)*t=𝟙) : B p (Y o) (Y w) = r*r := by
    rw [origin p c b t weak first ht,cl104_pow_succ,cl104_pow_succ,cl104_pow_zero,mul_one]
    cases first <;> cases weak <;> exact mul_one _

theorem toeplitz (x y : K) :
    det 𝟙 (x*y) (x*x) (x*y) 𝟙 (x*y) (x*x) (x*y) 𝟙 =
      (𝟙 + -(x*x))*((𝟙 + -(x*x)) + ((x*x)+(x*x))*((𝟙 + -y)*(𝟙 + y))) := by
    let A := PE.var o
    let G := PE.var (s o)
    let L := A*G
    let R := A*A
    exact polyCheck_sound (lookup [x,y]) (show polyCheck
      (PE.one*(PE.one*PE.one+-(L*L))+L*(L*R+-(PE.one*L))+R*(L*L+-(R*PE.one)))
      ((PE.one + -R)*((PE.one + -R) + (R+R)*((PE.one + -G)*(PE.one+G)))) = true from by decide +kernel)

theorem memory_volume (ht : (𝟙+r)*t=𝟙) :
    volume p Y = (𝟙 + -(r*r))*((𝟙 + -(r*r)) + ((r*r)+(r*r))*((𝟙 + -μ)*(𝟙 + μ))) := by
    have h₀ := lag_one p c b t weak first ht
    have h₁ := lag_two p c b t weak first ht
    have h₂ : B p (Y u) (Y w) = r*μ := (stationary p c b t ht weak first o u).trans h₀
    rw [volume,matrix,unit p c b t ht,unit p c b t ht,unit p c b t ht,
        omegaHaarCompletion_pair_comm p (Y u) (Y o),
        omegaHaarCompletion_pair_comm p (Y w) (Y o),
        omegaHaarCompletion_pair_comm p (Y w) (Y u),h₀,h₁,h₂,toeplitz]

include p c in
theorem factor_nonneg (ht : (𝟙+r)*t=𝟙) :
    𝟘 ≤ (𝟙 + -μ)*(𝟙 + μ) := by
    cases weak
    · change 𝟘 ≤ ((𝟙 : K) + -𝟙)*(𝟙+𝟙)
      rw [add_neg_cancel,zero_mul]
      exact TreeR.le_refl _
    · have h₁ := BankEigen.first_pos p c b t ht true
      have h₂ := BankEigen.first_pos p c b t ht false
      change 𝟘 < 𝟙 + (-𝟙)*κ at h₁
      change 𝟘 < 𝟙 + 𝟙*κ at h₂
      rw [neg_mul,one_mul] at h₁
      rw [one_mul] at h₂
      exact TreeR.le_of_lt (TreeR.mul_pos h₁ h₂)

theorem memory_volume_pos (ht : (𝟙+r)*t=𝟙) : 𝟘 < volume p Y := by
    obtain ⟨hp,hl⟩ := PaperFNativeSampling.native_outlet_survival_interval b
    have h₀ : r*r < 𝟙 := by
      have h := TreeR.mul_lt_mul_of_pos_left hp hl
      change r*r < r*𝟙 at h
      rw [mul_one] at h
      exact TreeR.lt_trans h hl
    have h₁ := TreeR.add_lt_add_right (-(r*r)) h₀
    rw [add_neg_cancel] at h₁
    have h₂ := TreeR.mul_pos hp hp
    have h₃ := TreeR.mul_le_mul_of_nonneg_left
        (TreeR.le_of_lt (r177Positive_add _ _ h₂ h₂)) (factor_nonneg p c b t weak ht)
    rw [mul_zero] at h₃
    have h₄ := TreeR.add_le_add_left (𝟙 + -(r*r)) h₃
    rw [add_zero] at h₄
    rw [memory_volume p c b t weak first ht]
    exact TreeR.mul_pos h₁ (TreeR.lt_of_lt_of_le h₁ h₄)

theorem no_single (ht : (𝟙+r)*t=𝟙) (f g : TreeN → TreeN → V p) (hf : samePlane p f) :
    ¬ gain p f g Y := by
    intro hg
    have h := memory_volume_pos p c b t weak first ht
    rw [necessary p f g Y hf hg] at h
    exact TreeR.lt_irrefl _ h

end CNNA.GramThree
