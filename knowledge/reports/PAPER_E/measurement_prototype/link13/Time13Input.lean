import Time13Echo

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)


open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration
local notation "P" => CNNA.PaperEActivation.price
local notation "T" => CNNA.PaperERegeneration.tape
local notation "Ready" => ffDRPPhaseReady
local notation "inp" => CNNA.PaperEClock.inlet
local notation "duration₀" => CNNA.PaperEPadding.clock
local notation "shots" => CNNA.PaperETrain.tick

variable (n : TreeN) (d : TreeN → TreeN) (i : Bool)


def emitted (t : TreeN) :=
  side (cell p r.c (travel r.T (wire p r.c r.z n d) t) r.z) i

def fluence : TreeN → F
  | [] => 𝟘
  | _::t => PaperETrain.dose (emitted r n d i (s t)) + fluence t

theorem flight (t : TreeN) :
    field p r.c r.T r.z r.a r.b (wire p r.c r.z n d) i (distance r i + t) =
    emitted r n d i t := by
  have he := CNNA.PaperEFront.delay r.hh (wire p r.c r.z n d) r.z r.b r.a t
  cases i
  · have m := congrArg Prod.snd he; exact m
  · have m := congrArg Prod.fst he; exact m

theorem before {t : TreeN} (ht : L t (distance r i)) :
    inp r n d i t = 𝟘 :=
  pre r.hh r.z _ _ ht rfl

theorem deposited (t : TreeN) :
    inp r n d i (distance r i + t) = fluence r n d i t := by
  induction t with
  | nil =>
    rw [show distance r i+[] = distance r i from TreeN.add_zero _]
    exact before r n d i (TreeN.le_refl _)
  | cons c t ih =>
    cases c
    change inp r n d i (distance r i+s t) = PaperETrain.dose (emitted r n d i (s t)) + fluence r n d i t
    rw [← ih,TreeN.add_succ,CNNA.PaperEClock.inlet,input_step r.hh,← TreeN.add_succ]
    exact congrArg (fun x => PaperETrain.dose x + inp r n d i (distance r i+t)) (flight r n d i (s t))

theorem stored_input {t : TreeN} (ht : L (distance r i + t) (variableBudget r.a r.b n d)) :
    inputAt r (runAt r n d (distance r i + t)) i = fluence r n d i t :=
  (read_clock r n d ht i).2.trans (deposited r n d i t)

theorem used_tape {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) :
    (runAt r n d t).used i = T p r.g r.κ P r.K (inp r n d i) t := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le ht
  rw [runAt,hj,CNNA.PaperERegeneration.realized]
  rfl

def emptySlots : TreeN → List (H p)
  | [] => []
  | _::t => Ready p r.g :: emptySlots t

theorem empty_fixed (k : TreeN) :
    recoat p r.g r.κ (emptySlots r k) = emptySlots r k := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    change renew p r.g r.κ (Ready p r.g) :: recoat p r.g r.κ (emptySlots r k) = _
    rw [renew_dark,ih];rfl

theorem empty_mass (k : TreeN) : mass p r.g (emptySlots r k) = 𝟘 := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    change lamp p r.g (Ready p r.g) + mass p r.g (emptySlots r k) = _
    rw [lamp_ready,ih,zero_add]

theorem startup (hk : 𝟘 ≤ r.K) {t : TreeN} (ht : L t (distance r i)) :
    T p r.g r.κ P r.K (inp r n d i) t = emptySlots r t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    rw [CNNA.PaperERegeneration.tape,ih (TreeN.le_trans (TreeN.le_succ _) ht)]
    rw [PaperEActivation.fresh,empty_fixed,empty_mass,zero_add,one_mul,before r n d i (t:=s t) ht,zero_add]
    have hn := TreeR.add_le_add_right (-P) (TreeR.le_of_lt price_pos)
    rw [add_neg_cancel,zero_add] at hn
    have hu := TreeR.mul_le_mul_of_nonneg_left hk hn
    rw [mul_zero] at hu
    rw [contact_ready p r.g _ _ hu]
    rfl

end CNNA.PaperERadar
