import Unit15Errors
import RegrowthCollision
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

variable (p : N) (g : FFLateralSite)

def Aux : TreeN → Type
  | [] => C
  | _::n => Aux n × Aux n

def size : (n : TreeN) → Aux n → F
  | [],d => d.1*d.1+d.2*d.2
  | _::n,d => size n d.1 + size n d.2

def attach : (n : TreeN) → Aux n → H p → Bank p n
  | [],d,v => (S p d.1 v,S p d.2 v)
  | _::n,d,v => (attach n d.1 v,attach n d.2 v)

theorem cross (n : TreeN) (d : Aux n) (v w : H p) :
    form p n (attach p n d v) (attach p n d w) = (size n d * B p v w,𝟘) := by
  induction n with
  | nil =>
    change externalHermitian p (S p d.1 v,S p d.2 v) (S p d.1 w,S p d.2 w) =
        ((d.1*d.1 + d.2*d.2)*B p v w,𝟘)
    rw [externalHermitian_coordinates]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    apply Prod.ext
    · exact (by dsimp only;rw [right_distrib,mul_assoc,mul_assoc])
    · dsimp only
      rw [mul_left_comm d.1 d.2,add_neg_cancel]
  | cons h n ih =>
    change join (form p n (attach p n d.1 v) (attach p n d.1 w))
       (form p n (attach p n d.2 v) (attach p n d.2 w)) = ((size n d.1+size n d.2)*B p v w,𝟘)
    rw [ih,ih,right_distrib]
    dsimp only [join]
    rw [add_zero]

variable {p} {n : TreeN}

inductive Protocol (p : N) (n : TreeN) : (H p → Bank p n) → Prop
  | start (d : Aux n) (h : size n d = 𝟙) : Protocol p n (attach p n d)
  | after {f : H p → Bank p n} (hf : Protocol p n f)
      (next w : Bank p n → Bank p n) (hu : Iso p n next w) : Protocol p n (next ∘ f)

variable {f : H p → Bank p n}

theorem gram (hf : Protocol p n f) (v w : H p) :
    form p n (f v) (f w) = (B p v w,𝟘) := by
  induction hf with
  | start d h => rw [cross,h,one_mul]
  | after hf next w hu ih => rw [Function.comp_apply,Function.comp_apply,hu.inner,ih]

theorem realgram (hf : Protocol p n f) (v w : H p) :
    K p n (f v) (f w) = J*B p v w := by
  rw [kernel,gram hf]

theorem norm_live (hf : Protocol p n f) {v : H p} (hv : Live p g v) :
    K p n (f v) (f v) = 𝟙 := by
  rw [realgram hf,omegaHaarCompletion_pair_self,hv.2,left_distrib,mul_one,c109_half_double]

theorem distance (hf : Protocol p n f) {v : H p} (hv : Live p g v) :
    let z := K p n (f (R p g)) (f v)
    z*z = 𝟙 + -lamp p g v := by
  have he := overlap p g v hv 𝟙 𝟘 o
  have hp : K p o (dark p g o) (supply p v 𝟙 𝟘 o 𝟙) = J*B p (R p g) v := by
    rw [kernel,dark,product_law,one_mul,one_mul]
    change J*(𝟙*B p (R p g) v) = _
    rw [one_mul]
  rw [hp] at he
  change _ = 𝟙 * (𝟙 + -lamp p g v) at he
  rw [one_mul] at he
  rw [realgram hf]
  exact he

theorem no_extra (hf : Protocol p n f) {v : H p} (hv : Live p g v)
    {lit rest : Bank p n → Bank p n → F}
    (hc : Channels p n lit rest) (hd : lit (f (R p g)) (f (R p g)) = 𝟘) :
    lit (f v) (f v) ≤ lamp p g v := by
  have h := limit p hc _ _ (norm_live g hf (ready_live p g)) (norm_live g hf hv) hd
  rw [distance g hf hv] at h
  have ht := TreeR.add_le_add_right (lamp p g v) h
  rw [add_assoc,add_assoc,neg_add_cancel,add_zero] at ht
  have hw := TreeR.add_le_add_right (-𝟙) ht
  rwa [add_assoc,add_neg_cancel,add_zero,add_right_comm 𝟙,add_neg_cancel,zero_add] at hw

theorem full_dark (hf : Protocol p n f) {v : H p} (hv : Live p g v)
    {lit rest : Bank p n → Bank p n → F}
    (hc : Channels p n lit rest) (h : lit (f v) (f v) = 𝟙) :
    𝟙 + -lamp p g v ≤ lit (f (R p g)) (f (R p g)) := by
  have he := full_cost p hc (f (R p g)) (f v) (norm_live g hf hv) h
  rwa [distance g hf hv] at he

end CNNA.PaperEUnit.Limits
