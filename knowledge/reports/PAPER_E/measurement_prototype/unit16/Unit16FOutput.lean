import Unit16FInput
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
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

def finished (n : TreeN) (x y : V p) : Bank p (s n) :=
  (path p false n x,path p true n y)

theorem wire_vac (t : F) : wire p g 𝟙 t (vac p o) = vac p o := by
  have h := wire_arm p g t (R p g) 𝟘
  rwa [arm,arm,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h

theorem drive_route (n : TreeN) (x y : V p) :
    drive p g n (extend p n (x,y)) = finished p n (wire p g 𝟙 𝟘 x) (wire p g 𝟙 𝟙 y) := by
  induction n generalizing x y with
  | nil => rfl
  | cons i n ih =>
    cases i
    have h := ih x (vac p o)
    have k := ih (vac p o) y
    unfold extend finished at h k
    rw [wire_vac,path_dark,path_dark] at h
    rw [wire_vac,path_dark] at k
    exact Prod.ext h k

def start (a b : F) := supply p (R p g) a b u 𝟙

theorem start_pair (a b : F) : start p g a b = (arm p (R p g) a,arm p (R p g) b) := by
  change (arm p (R p g) (𝟙*a),arm p (R p g) (𝟙*b)) = _
  rw [one_mul,one_mul]

def state (n : TreeN) (a b : F) := drive p g n (extend p n (start p g a b))

theorem output (n : TreeN) (a b : F) :
    state p g n a b = finished p n (arm p (R p g) a) (arm p (Q p g u) b) := by
  rw [state,start_pair]
  refine (drive_route p g n (arm p (R p g) a) (arm p (R p g) b)).trans ?_
  rw [wire_arm,wire_arm,
    contact_ready p g _ _ (by rw [mul_zero]; exact TreeR.le_refl _),
    contact_fire p g _ _ (by rw [mul_one]; exact TreeR.le_refl _)]
  rfl

theorem price (n : TreeN) (a b : F) (h : a*a+b*b=𝟙) :
    (form p (s n) (state p g n a b) (state p g n a b)).1 = 𝟙+𝟙 := by
  rw [state,(reversible p g n).inner,(linear_extension p n).2.2,start,
     input_norm p _ _ _ h,ready_energy]

theorem path_lamp (i : Bool) (n : TreeN) (x : V p) :
    meter p g n (path p i n x) = meter p g o x := by
  have h (m : TreeN) : meter p g m (vac p m) = 𝟘 := by
    induction m with
    | nil =>
      change lamp p g (Z p) + lamp p g (Z p) = _
      rw [lamp,omegaHaarCompletion_reminimize_zero,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_zero_left,add_zero]
    | cons j m ih =>
      change meter p g m (vac p m) + meter p g m (vac p m) = _
      rw [ih,add_zero]
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i
    · exact (congr (congrArg (fun z : F => (z + ·)) ih) (h n)).trans (add_zero _)
    · exact (congr (congrArg (fun z : F => (z + ·)) (h n)) ih).trans (zero_add _)

theorem terminal (n : TreeN) (a b : F) : meter p g (s n) (state p g n a b) = b*b := by
  rw [output]
  change meter p g n (path p false n (arm p (R p g) a)) +
    meter p g n (path p true n (arm p (Q p g u) b)) = _
  rw [path_lamp,path_lamp,arm_meter,arm_meter,lamp_ready,lamp_record,mul_zero,zero_add,mul_one]

end CNNA.PaperEUnit.Cascade
