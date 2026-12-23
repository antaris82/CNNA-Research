import Det14Drive
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
namespace CNNA.PaperELive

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
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

variable (hk : 𝟘 ≤ r.K) (f : TreeN → C)
include hk

theorem warmup (δ : TreeN) (h0 : ∀ t, lt t δ → f t = (𝟘,𝟘)) (i : Bool)
    {t : TreeN} (ht : L t (distance r i + δ)) :
    tapeOf p r.g r.κ P r.K (counted r f i) t = emptySlots r t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    rw [PaperERegeneration.tape,ih (TreeN.le_trans (TreeN.le_succ _) ht)]
    rw [PaperEActivation.fresh,empty_fixed,empty_mass,zero_add,one_mul,
        counted_before r f i δ h0 (t:=s t) ht,zero_add]
    have hn := TreeR.add_le_add_right (-P) (TreeR.le_of_lt price_pos)
    rw [add_neg_cancel,zero_add] at hn
    have hu := TreeR.mul_le_mul_of_nonneg_left hk hn
    rw [mul_zero] at hu
    rw [contact_ready p r.g _ _ hu]
    rfl

variable (n : TreeN) (d : TreeN → TreeN) (δ : TreeN) (h0 : ∀ v, lt v δ → f v = (𝟘,𝟘))
include h0

theorem replay_prefix (i : Bool) (t a : TreeN)
    (h : ∀ v, lt v t → side (f (δ+v)) i = emitted r n d i (s v)) :
    (observe r f ((δ+t)+a) (δ+t)).used i =
       tapeOf p r.g r.κ P r.K (Y r n d i) t ++ emptySlots r δ := by
  rw [actual_receiver]
  change tapeOf p r.g r.κ P r.K (counted r f i) (δ+t) = _
  induction t with
  | nil =>
    rw [show δ + [] = δ from TreeN.add_zero _]
    exact warmup r hk f δ h0 i (TreeN.le_add_left _ _)
  | cons c t ih =>
    cases c
    change tapeOf p r.g r.κ P r.K (counted r f i) (δ+s t) = _
    rw [TreeN.add_succ]
    have he := ih (fun v hv => h v (TreeN.lt_of_succ_le
         (TreeN.le_trans (TreeN.succ_le_of_lt hv) (TreeN.le_succ _))))
    change PaperEActivation.fresh p r.g P r.K (counted r f i (s (δ+t)))
      (tapeOf p r.g r.κ P r.K (counted r f i) (δ+t)) ::
      recoat p r.g r.κ (tapeOf p r.g r.κ P r.K (counted r f i) (δ+t)) = _
    rw [he,← TreeN.add_succ,live_input r f n d i δ h0 (s t) h,PaperEActivation.fresh,unused,recoat_empty]
    rfl

theorem replay (h : ∀ v i, side (f (δ+v)) i = emitted r n d i (s v))
    (i : Bool) (t a : TreeN) :
    (observe r f ((δ+t)+a) (δ+t)).used i =
       tapeOf p r.g r.κ P r.K (Y r n d i) t ++ emptySlots r δ :=
  replay_prefix r hk f n d δ h0 i t a fun v _ => h v i

theorem comparison (h : ∀ v i, side (f (δ+v)) i = emitted r n d i (s v))
    (i : Bool) (t a : TreeN) (ht : L t (variableBudget r.a r.b n d)) :
    let b := observe r f ((δ+t)+a) (δ+t)
    b.used i = (runAt r n d t).used i ++ emptySlots r δ ∧
    mass p r.g (b.used i) = mass p r.g ((runAt r n d t).used i) := by
  dsimp only
  rw [replay r hk f n d δ h0 h i,used_tape r n d i ht,unused]
  exact ⟨rfl,rfl⟩

end CNNA.PaperELive
