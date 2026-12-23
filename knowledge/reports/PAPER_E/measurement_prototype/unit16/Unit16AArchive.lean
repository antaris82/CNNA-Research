import Unit16ALedger
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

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
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

local notation "L" => TreeN.PathLE

def latency := distance r true + distance r false

theorem after_delay (j : TreeN) : index r j = latency r + j := by
  rw [index,latency,TreeN.add_assoc,TreeN.add_comm j,TreeN.add_assoc]

theorem silent (f : TreeN → C) (i : Bool) (k t : TreeN) (ht : L t (distance r i + k)) :
    readAt p r.c i k (caught r f t) = 𝟘 := by
  induction k generalizing t with
  | nil =>
    cases t with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons h t =>
      cases h
      rw [show distance r i + [] = distance r i from TreeN.add_zero _] at ht
      exact (signed_write r f i t).trans (dark_before r f i ht)
  | cons h k ih =>
    cases h
    cases t with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons l t =>
      cases l
      change L (s t) (distance r i + s k) at ht
      rw [TreeN.add_succ] at ht
      exact (retained_read r (caught r f t) (f t) i k).trans
        (ih t (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le ht)))

theorem unfilled (f : TreeN → C) (t : TreeN) (h : L t (latency r)) :
    takePair r (caught r f t) = (𝟘,𝟘) := by
  have hw : L t (distance r false + distance r true) := by
    rw [TreeN.add_comm]
    exact h
  exact Prod.ext (silent r f true (distance r false) t h)
                 (silent r f false (distance r true) t hw)

variable (op : Bank p u → Bank p u) {back : Bank p u → Bank p u} (hi : Iso p u op back)
include hi

theorem sent_pair (f h : TreeN → C) (t : TreeN) :
    J*(form p u (sent r g op f t) (sent r g op h t)).1 =
      dot (takePair r (caught r f (s t))) (takePair r (caught r h (s t))) := by
  have he := debit r g op hi f h t
  rw [returned,returned] at he
  rw [← no_distortion r g op,← no_distortion r g op]
  exact CRing.add_left_cancel (he.trans (removed r _ _).symm)

theorem initial_silence (f h : TreeN → C) (t : TreeN) (ht : L t (latency r)) :
    archive r g op f h t = 𝟘 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a
    change archive r g op f h (s t) = _
    rw [next_archive,sent_pair r g op hi,unfilled r f (s t) ht,
      ih (TreeN.le_trans (TreeN.le_succ _) ht)]
    simp only [dot,zero_mul,zero_add]

theorem faithful (f h : TreeN → C) (n : TreeN) :
    archive r g op f h (latency r+n) = packetPair f h n := by
  induction n with
  | nil =>
    rw [show latency r+[] = latency r from TreeN.add_zero _]
    exact initial_silence r g op hi _ _ _ (TreeN.le_refl _)
  | cons a n ih =>
    cases a
    change archive r g op f h (latency r+s n) = _
    rw [TreeN.add_succ,next_archive,ih,sent_pair r g op hi,← after_delay,← pick_index,
      collected,collected]
    rfl

end CNNA.PaperEUnit.Arrival
