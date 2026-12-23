import Det14Transfer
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

open CNNA.NullScreen CNNA.PaperELag CNNA.PaperELagCoding
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "tick" => CNNA.PaperETrain.tick

variable (n : TreeN) (d : TreeN → TreeN) (δ : TreeN) (v : TreeN → Bench p)

def lagOf (Λ : Lorentz) (z : V) (x y : F) (k l : TreeN) :=
  correctedTime r Λ z x false (atRow r d δ v false (k+l)) +
    -correctedTime r Λ z y true (atRow r d δ v true k)

def actualPair (Λ : Lorentz) (z : V) (x y : F) (k : TreeN) (dt : F) : Prop :=
  rise r d δ v true k ∧ ∃ j, L (s (s (k+j))) n ∧
    rise r d δ v false (k+j) ∧ lagOf r d δ v Λ z x y (s (s k)) j = dt

variable (ht : Tracks r n d δ v)
include ht

theorem live_exclusive (hs : Scheduled r n d) {k : TreeN} (hk : L (s (s k)) n) :
    (rise r d δ v false k ∧ ¬rise r d δ v true k) ∨
    (¬rise r d δ v false k ∧ rise r d δ v true k) := by
  rw [rise_iff r n d δ v ht hs false hk,rise_iff r n d δ v ht hs true hk]
  exact ((PaperEPrototype.limit_prototype p k).2.2 k (TreeN.le_refl k)).1

theorem corrected (Λ : Lorentz) (z : V) (x : F) (i : Bool)
    {k : TreeN} (hk : L k n) :
    correctedTime r Λ z x i (atRow r d δ v i k) =
      num δ + correctedTime r Λ z x i (snapshot r n d i k) := by
  rw [timestamp r n d Λ z x i hk,correctedTime,samplePoint,CNNA.PaperESpace.frame,remove_origin,
      observer,atRow,(ht _ (saved r n d hk i) i).1,rowEnd]
  change num (δ+(_+_)) + -num _ = _
  rw [natR_add,natR_add,add_assoc,add_comm (num (path r.a r.b i)),add_assoc,
      add_neg_cancel,add_zero]

theorem lag_eq (Λ : Lorentz) (z : V) (x y : F) {k l : TreeN} (hk : L (k+l) n) :
    lagOf r d δ v Λ z x y k l = delayFrom r n d Λ z x y k l := by
  rw [lagOf,corrected r n d δ v ht Λ z x false hk,
      corrected r n d δ v ht Λ z y true (TreeN.le_trans (TreeN.le_add k l) hk),
      neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  rfl

theorem paired (Λ : Lorentz) (z : V) (x y : F) {k : TreeN} (hk : L (s (s k)) n) (dt : F) :
    actualPair r n d δ v Λ z x y k dt ↔ timedPair r n d Λ z x y k dt := by
  rw [actualPair,timedPair,rise_eq r n d δ v ht true hk]
  have he (j : TreeN) (hj : L (s (s (k+j))) n) :
      lagOf r d δ v Λ z x y (s (s k)) j = delayFrom r n d Λ z x y (s (s k)) j :=
    lag_eq r n d δ v ht Λ z x y (by rw [TreeN.succ_add,TreeN.succ_add]; exact hj)
  constructor
  · rintro ⟨hb,j,hj,ha,hc⟩
    exact ⟨hb,j,hj,(rise_eq r n d δ v ht false hj).mp ha,(he j hj).symm.trans hc⟩
  · rintro ⟨hb,j,hj,ha,hc⟩
    exact ⟨hb,j,hj,(rise_eq r n d δ v ht false hj).mpr ha,(he j hj).trans hc⟩

theorem live_pair_iff (hs : Scheduled r n d) (Λ : Lorentz) (z : V) (x y : F)
    {k l : TreeN} (hk : L (s (s (k+l))) n) :
    actualPair r n d δ v Λ z x y k (num (span d (s (s k)) l)) ↔ event l k = 𝟙 := by
  have hu : L (s (s k)) n := TreeN.le_trans (TreeN.PathLE.succ_le _ _
      (TreeN.PathLE.succ_le _ _ (TreeN.le_add k l))) hk
  exact (paired r n d δ v ht Λ z x y hu _).trans (pair_iff r n d hs Λ z x y hk)

end CNNA.PaperELive
