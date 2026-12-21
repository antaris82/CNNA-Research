import Phase3_0253.CR5901637bMemoryGeometry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.WeightedPair

namespace CNNA.MemoryLaw

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g (s o)
local notation "Y" => ffLateralOut p h (s o)
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "T" => run p c b
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r
local notation "M" => ray p c b t
local notation "L" => leak p c b
local notation "J" => MemoryGeometry.flip p c b t


def select (weak : Bool) (x : V p) : V p := if weak then J x else x
def correct (weak : Bool) (x : V p) := select p c b t weak (L x)
def drive (weak : Bool) (x : V p) := correct p c b t weak (T x)
def inverse (weak : Bool) (x : V p) :=
    ewBridgeOutletInv p g c.k b (ewBridgeOutletInv p h c.k b (L (select p c b t weak x)))

local notation "F" => drive p c b t
local notation "I" => inverse p c b t
local notation "H" => select p c b t

theorem correct_pair (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x y : V p) :
    B p (correct p c b t weak x) (correct p c b t weak y) = B p x y := by
    have e := ff_outlet_rank_pair p 𝟙 _ x y (leak_norm p c b)
    cases weak
    · exact e
    · exact (ff_outlet_rank_pair p t _ (L x) (L y) (flip_norm p c b t ht)).trans e

theorem pair (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x y : V p) :
    B p (F weak x) (F weak y) = B p x y :=
    (correct_pair p c b t ht weak _ _).trans (preserved_pair p c b x y)

theorem twice (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) : H weak (H weak x) = x := by
    cases weak
    · rfl
    · exact ff_outlet_rank_involutive p t _ x (flip_norm p c b t ht)

theorem reversible (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) :
    I weak (F weak x) = x ∧ F weak (I weak x) = x := by
    have hL (z : V p) : L (L z) = z :=
        ff_outlet_rank_involutive p 𝟙 _ z (leak_norm p c b)
    unfold inverse drive correct run
    constructor
    · rw [twice p c b t ht,hL,cl104_inv_step p h c.k c.lo,cl104_inv_step p g c.k c.ko]
    · rw [cl104_step_inv p g c.k c.ko,cl104_step_inv p h c.k c.lo,hL,twice p c b t ht]

theorem linear_add (weak : Bool) (x y : V p) :
    F weak (A p x y) = A p (F weak x) (F weak y) := by
    unfold drive correct run
    rw [cl104_step_add p g c.k,cl104_step_add p h c.k]
    cases weak <;> simp only [select,leak,MemoryGeometry.flip,ite_true,
        Bool.false_eq_true,ite_false,ff_outlet_rank_add]

theorem linear_scale (weak : Bool) (u : K) (x : V p) :
    F weak (S p u x) = S p u (F weak x) := by
    unfold drive correct run
    rw [cl104_step_scale p g c.k,cl104_step_scale p h c.k]
    cases weak <;> simp only [select,leak,MemoryGeometry.flip,ite_true,
        Bool.false_eq_true,ite_false,ff_outlet_rank_scale]

theorem linear_zero (weak : Bool) : F weak (Z p) = Z p := by
    have hh := linear_scale p c b t weak 𝟘 U
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hh
    exact hh

theorem bank_write (j : TreeN) (w : K × K) :
    B p U (write p c j w) = 𝟘 ∧ B p W (write p c j w) = 𝟘 := by
    have hy : B p U (ffLateralOut p h (s j)) = 𝟘 := cl104_gUV p h c.k c.lo _
    simp only [write,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUV p g c.k c.ko,hy,spare_x,spare_y,mul_zero,add_zero,and_self]

theorem select_write (weak : Bool) (j : TreeN) (w : K × K) :
    H weak (write p c j w) = write p c j w := by
    cases weak
    · rfl
    · apply ff_outlet_rank_pass
      rw [normFlip,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_scale_left,(bank_write p c j w).1,(bank_write p c j w).2,
          mul_zero,mul_zero,add_zero]

theorem fly (weak : Bool) (j : TreeN) (w : K × K) :
    F weak (write p c j w) = write p c (s j) w := by
    have hx := read_other p c (Ne.symm (TreeN.succ_ne_zero j)) w
    have hl : L (write p c (s j) w) = write p c (s j) w := by
        apply ff_outlet_rank_pass
        simp only [normLeak,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            (bank_write p c (s j) w).2,show B p X (write p c (s j) w) = 𝟘 from congrArg Prod.fst hx,
            show B p Y (write p c (s j) w) = 𝟘 from congrArg Prod.snd hx,mul_zero,add_zero]
    rw [drive,correct,step_write,hl,select_write]

theorem turn_eq (ht : (𝟙+r)*t=𝟙) :
    t*(a+a) + -(t*(q*q)*a) = a ∧ t*(a+a)*a + t*(q*q) = 𝟙 := by
    have hh := DirectionWalk.acts b t ht false true
    rw [DirectionWalk.increment] at hh
    simp only [DirectionWalk.direction,r173RotationMul,mul_one] at hh
    exact ⟨congrArg Prod.fst hh,(add_comm _ _).trans (congrArg Prod.snd hh)⟩

theorem bank_split : T U = A p (S p r U) (write p c o (shape b false)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [IntrinsicOrder.initial_state]
    simp only [shape,Bool.false_eq_true,ite_false,write,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right]
    rw [left_distrib,← mul_assoc,← mul_assoc a q,add_assoc,add_comm (_ * B p z Y)]

theorem blend (u v l k x y : K) :
    l*(r*u+(q*x+(a*q)*y))+k*(r*v+(-(a*q)*x+q*y)) =
    r*(l*u+k*v)+(((l + -(k*a))*q)*x + ((l*a + k)*q)*y) := by
    let i := PE.var o
    let j := PE.var (s o)
    let m := PE.var (s (s o))
    let n := PE.var (s (s (s o)))
    let f := PE.var (s (s (s (s o))))
    let g₀ := PE.var (s (s (s (s (s o)))))
    let u₀ := PE.var (s (s (s (s (s (s o))))))
    let v₀ := PE.var (s (s (s (s (s (s (s o)))))))
    exact polyCheck_sound (lookup [a,q,l,k,x,y,u,v]) (show polyCheck
        (m*((i*i)*u₀+(j*f+(i*j)*g₀))+n*((i*i)*v₀+(-(i*j)*f+j*g₀)))
        ((i*i)*(m*u₀+n*v₀)+(((m + -(n*i))*j)*f + ((m*i + n)*j)*g₀)) = true from by decide +kernel)

theorem base_ray (ht : (𝟙+r)*t=𝟙) (d : Bool) :
    F false (M d) = A p (S p r (M d)) (write p c o (shape b d)) := by
    cases d
    · exact (leak_bank p c b).trans (bank_split p c b)
    · let u := t*(a+a)
      let v := t*(q*q)
      change F false (A p (S p u U) (S p v W)) = _
      rw [linear_add,linear_scale,linear_scale]
      change A p (S p u (L (T U))) (S p v (L (T W))) = _
      rw [leak_bank,bank_split,leak_spare]
      apply omegaHaarCompletion_pair_ext p
      intro z
      have hh := blend b (B p z U) (B p z W) u v (B p z X) (B p z Y)
      have e₁ : u + -(v*a) = a := (turn_eq b t ht).1
      have e₂ : u*a + v = 𝟙 := (turn_eq b t ht).2
      rw [e₁,e₂,one_mul] at hh
      simp only [write,shape,ray,ite_true,Bool.false_eq_true,ite_false,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right]
      exact hh

theorem on_ray (ht : (𝟙+r)*t=𝟙) (weak d : Bool) :
    F weak (M d) = A p (S p r (M (follow weak d))) (write p c o (shape b d)) := by
    cases weak
    · exact base_ray p c b t ht d
    · change J (F false (M d)) = _
      rw [base_ray p c b t ht]
      have hw : J (write p c o (shape b d)) = _ := select_write p c b t true o (shape b d)
      have hf : J (M d) = M (follow true d) := flip_ray p c b t ht d
      unfold MemoryGeometry.flip at hw hf ⊢
      rw [ff_outlet_rank_add,ff_outlet_rank_scale,hw,hf]

theorem ray_unit (ht : (𝟙+r)*t=𝟙) (d : Bool) : B p (M d) (M d) = 𝟙 := by
    cases d
    · exact cl104_gUU p g c.k
    · have hJ : J U = M true := flip_ray p c b t ht false
      rw [← hJ]
      exact (ff_outlet_rank_pair p t _ U U (flip_norm p c b t ht)).trans (cl104_gUU p g c.k)

theorem ray_blank (d : Bool) (j : TreeN) : atOut p c (M d) j = (𝟘,𝟘) := by
    have hy : B p (ffLateralOut p h (s j)) U = 𝟘 := cl104_gVU p h c.k c.lo _
    cases d <;> simp only [ray,ite_true,Bool.false_eq_true,ite_false,atOut,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        x_spare,y_spare,cl104_gVU p g c.k c.ko,hy,mul_zero,add_zero]

end CNNA.MemoryLaw
