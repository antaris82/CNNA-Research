import Phase3_0252.CRbb48f6c0OrbitRigidity
import Phase3_0252.CRbb48f6c0DirectionWalk
import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation

namespace CNNA.MemoryGeometry

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : F)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g (s o)
local notation "Y" => ffLateralOut p h (s o)
local notation "U" => cl104U p g c.k
local notation "T" => run p c b
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def spare := mode p g c.k (s o)
local notation "W" => spare p c

def normLeak := A p (S p q W) (A p (S p a X) (S p (-𝟙) Y))
def normFlip := A p (S p (𝟙 + -a) U) (S p (-(𝟙 + a)) W)
def leak := ffOutletRankReflection p 𝟙 (normLeak p c b)
def flip := ffOutletRankReflection p t (normFlip p c b)
def ray (d : Bool) := if d then A p (S p (t*(a+a)) U) (S p (t*(q*q)) W) else U

theorem spare_unit : B p W W = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).1 (s o)

theorem bank_spare : B p U W = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).2 o (s o) (Ne.symm (TreeN.succ_ne_zero o))

theorem spare_bank : B p W U = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (bank_spare p c)

theorem spare_x (j : TreeN) : B p W (ffLateralOut p g j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.first.out (cl104_k_ne_out g c.k c.ko) (s o) j

theorem spare_y (j : TreeN) : B p W (ffLateralOut p h j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.second.out (cl104_k_ne_out h c.k c.lo) (s o) j

theorem x_spare (j : TreeN) : B p (ffLateralOut p g j) W = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (spare_x p c j)

theorem y_spare (j : TreeN) : B p (ffLateralOut p h j) W = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (spare_y p c j)

theorem spare_clean : clean p c W := by
    intro j
    exact ⟨ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.k
        (Ne.symm (cl104_k_ne_in g c.k c.ki)) j (s o),
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.second.inlet c.k
        (Ne.symm (cl104_k_ne_in h c.k c.li)) j (s o)⟩

theorem spare_empty : emptySlots p c W := ⟨x_spare p c o,y_spare p c o⟩

private theorem keep_mode (u : FFLateralSite) (k : Child (r248Arity u.arity))
    (ho : k.idx ≠ u.out.idx) (hi : k.idx ≠ u.inlet.idx) :
    ewBridgeOutletStep p u k b (mode p u k (s o)) = mode p u k (s o) := by
    let m := mode p u k (s o)
    have hu : B p (cl104U p u k) m = 𝟘 :=
        (ff_buffer_arm_gram p u.node u.arity k).2 o (s o) (Ne.symm (TreeN.succ_ne_zero o))
    have hv : B p (ffLateralOut p u o) m = 𝟘 :=
        ff_buffer_arms_orthogonal p u.node u.arity u.out k (Ne.symm (cl104_k_ne_out u k ho)) o (s o)
    have hl := ff_lateral_other_cut_fixed p u false k ho hi m
    have hw : omegaHaarCompletion_reminimize p (ffBufferRead u.node u.arity k) m = m :=
        ff_buffer_read_same p u.node u.arity k (s o)
    rw [hw] at hl
    rw [ewBridgeOutletStep,cl104_rot_spectator p u k b m hu hv]
    exact hl

theorem run_spare : T W = W := by
    have hs : ewBridgeOutletStep p g c.k b W = W := keep_mode p b g c.k c.ko c.ki
    rw [run,hs]
    exact keep_mode p b h c.k c.lo c.li

theorem leak_norm : 𝟙 * B p (normLeak p c b) (normLeak p c b) = 𝟙 + 𝟙 := by
    simp only [normLeak,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        spare_unit,spare_x,spare_y,x_spare,y_spare,cl104_gVV,cross,rev_cross,
        mul_one,one_mul,mul_zero,zero_add,add_zero,neg_mul_neg]
    rw [← add_assoc,cl104_beta_sq]

theorem flip_norm (ht : (𝟙+a*a)*t = 𝟙) :
    t * B p (normFlip p c b) (normFlip p c b) = 𝟙 + 𝟙 := by
    simp only [normFlip,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        spare_unit,bank_spare,spare_bank,cl104_gUU,mul_one,mul_zero,zero_add,add_zero,neg_mul_neg]
    let i := PE.var o
    have hc : (𝟙 + -a)*(𝟙 + -a)+(𝟙+a)*(𝟙+a) = (𝟙+a*a)+(𝟙+a*a) :=
        polyCheck_sound (lookup [a]) (show polyCheck ((PE.one + -i)*(PE.one + -i)+(PE.one+i)*(PE.one+i))
            ((PE.one+i*i)+(PE.one+i*i)) = true from by decide +kernel)
    rw [hc,mul_comm,right_distrib,ht]

theorem leak_bank : leak p c b (T U) = T U := by
    apply ff_outlet_rank_pass
    rw [IntrinsicOrder.initial_state]
    have hy : B p Y U = 𝟘 := cl104_gVU p h c.k c.lo _
    simp only [normLeak,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        spare_bank,spare_x,spare_y,cl104_gVU p g c.k c.ko,hy,cl104_gVV,
        cross,rev_cross,mul_one,mul_zero,zero_add,add_zero,mul_neg]
    rw [mul_comm q a,neg_add_cancel]

theorem leak_spare :
    leak p c b (T W) = A p (S p (a*a) W) (write p c o (-(a*q),q)) := by
    rw [run_spare]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [leak,ffOutletRankReflection,normLeak,write,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        spare_unit,x_spare,y_spare,mul_one,one_mul,mul_zero,add_zero,neg_mul]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    have hc : B p z W + -(q*(q*B p z W + (a*B p z X + -B p z Y))) =
        a*a*B p z W + (-((a*q)*B p z X)+q*B p z Y) + (𝟙 + -(q*q+a*a))*B p z W :=
        polyCheck_sound (lookup [a,q,B p z W,B p z X,B p z Y]) (show polyCheck
            (k + -(j*(j*k+(i*l + -m)))) (i*i*k + (-((i*j)*l)+j*m)+(PE.one + -(j*j+i*i))*k) =
            true from by decide +kernel)
    rw [cl104_beta_sq,add_neg_cancel,zero_mul,add_zero] at hc
    exact hc

theorem flip_bank (ht : (𝟙+a*a)*t = 𝟙) : flip p c b t U = ray p c b t true := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (flip p c b t U) = B p z (A p (S p (t*(a+a)) U) (S p (t*(q*q)) W))
    simp only [flip,ffOutletRankReflection,normFlip,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUU,spare_bank,mul_one,mul_zero,add_zero]
    have hn : q*q = 𝟙 + -(a*a) := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [hn]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    have hc : B p z U + -(t*(𝟙 + -a)*((𝟙 + -a)*B p z U + (-(𝟙+a))*B p z W)) =
        t*(a+a)*B p z U + t*(𝟙 + -(a*a))*B p z W + (𝟙 + -((𝟙+a*a)*t))*B p z U :=
        polyCheck_sound (lookup [a,t,B p z U,B p z W]) (show polyCheck
            (k + -(j*(PE.one + -i)*((PE.one + -i)*k + (-(PE.one+i))*l)))
            (j*(i+i)*k + j*(PE.one + -(i*i))*l + (PE.one + -((PE.one+i*i)*j))*k) =
            true from by decide +kernel)
    rw [ht,add_neg_cancel,zero_mul,add_zero] at hc
    exact hc

theorem flip_ray (ht : (𝟙+a*a)*t = 𝟙) (d : Bool) :
    flip p c b t (ray p c b t d) = ray p c b t (!d) := by
    cases d
    · exact flip_bank p c b t ht
    · rw [← flip_bank p c b t ht]
      exact ff_outlet_rank_involutive p t (normFlip p c b) U (flip_norm p c b t ht)

end CNNA.MemoryGeometry
