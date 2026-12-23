import Unit15Network
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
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
variable (p : N) (g : FFLateralSite)

def repeatProduct (a : F) : TreeN → F
  | [] => 𝟙
  | _::n => a * repeatProduct a n

def arm (v : H p) (a : F) : V p := (S p a v,Z p)

def supply (v : H p) (a b : F) : (n : TreeN) → F → Bank p n
  | [],d => arm p v d
  | _::n,d => (supply v a b n (d*a),supply v a b n (d*b))

theorem wire_arm (x : F) (v : H p) (a : F) :
    wire p g 𝟙 x (arm p v a) = arm p (contact p g 𝟙 x v) a := by
  have h := contact_scale p g 𝟙 x 𝟘 v
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  simp only [wire,arm,contact_scale,h]

theorem arm_meter (v : H p) (a : F) :
    meter p g o (arm p v a) = a*a*lamp p g v := by
  change lamp p g (S p a v) + lamp p g (Z p) = _
  have aux (r : F) : lamp p g (S p r v) = r*r*lamp p g v := by
    rw [lamp,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_energy_scale]
    rfl
  have h := aux 𝟘
  rw [omegaHaarCompletion_scale_zero,zero_mul,zero_mul] at h
  rw [h,add_zero,aux]

theorem gap_zero (v : H p) (hv : Live p g v) :
    lamp p g (contact p g 𝟙 𝟘 v) = lamp p g v := by
  rw [contact_balance p g _ _ hv,mul_zero,yield_zero (TreeR.le_refl _),mul_zero,add_zero]

theorem gap_full (v : H p) (hv : Live p g v) :
    lamp p g (contact p g 𝟙 𝟙 v) = 𝟙 := by
  rw [contact_balance p g _ _ hv,mul_one,yield_one (TreeR.le_refl _),mul_one,
    add_left_comm,add_neg_cancel,add_zero]

theorem step_price (a b d l w : F) (h : a*a+b*b=𝟙) :
    (d*a)*(d*a)*(𝟙 + -(w*(𝟙 + -l))) + (d*b)*(d*b) =
      d*d*(𝟙 + -((a*a*w)*(𝟙 + -l))) := by
  rw [mul_mul_mul_comm d a d a,mul_mul_mul_comm d b d b,mul_assoc (d*d),← left_distrib,
      left_distrib (a*a),mul_one,mul_neg,← mul_assoc (a*a) w,
      add_right_comm,h]

theorem scan_law (v : H p) (a b : F) (h : a*a+b*b=𝟙)
    (n : TreeN) (d : F) (f : V p → V p) (w : H p) (hw : Live p g w)
    (hf : ∀ t, f (arm p v t) = arm p w t) :
    meter p g n (scan p g n f (supply p v a b n d)) =
      d*d*(𝟙 + -(repeatProduct (a*a) n * (𝟙 + -lamp p g w))) := by
  induction n generalizing d f w with
  | nil =>
    change meter p g o (f (arm p v d)) = d*d*(𝟙 + -(𝟙*(𝟙 + -lamp p g w)))
    rw [hf,arm_meter,one_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  | cons i n ih =>
    have hd (x : F) (t : F) : (wire p g 𝟙 x ∘ f) (arm p v t) = arm p (contact p g 𝟙 x w) t := by
      rw [Function.comp_apply,hf,wire_arm]
    have l := ih (d*a) _ _ (live_contact p g 𝟙 𝟘 hw) (hd 𝟘)
    have r := ih (d*b) _ _ (live_contact p g 𝟙 𝟙 hw) (hd 𝟙)
    rw [gap_zero p g w hw] at l
    rw [gap_full p g w hw,add_neg_cancel,mul_zero,neg_zero,add_zero,mul_one] at r
    exact (congr (congrArg (fun x : F => (x + ·)) l) r).trans
      (step_price a b d (lamp p g w) (repeatProduct (a*a) n) h)

def outcome (v : H p) (a b : F) (n : TreeN) :=
  meter p g n (scan p g n id (supply p v a b n 𝟙))

theorem actual_yield (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    outcome p g v a b n + repeatProduct (a*a) n * (𝟙 + -lamp p g v) = 𝟙 := by
  rw [outcome,scan_law p g v a b h n 𝟙 id v hv (fun _ => rfl),one_mul,one_mul,add_assoc,
    neg_add_cancel,add_zero]

end CNNA.PaperEUnit
