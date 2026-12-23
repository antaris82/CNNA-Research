import Sync12Decoder
import Herald12Digital

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperEHerald CNNA.PaperETrain CNNA.PaperEClock
namespace CNNA.PaperESync

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT

variable {p : N} {h : TreeN → Bool} {E : TreeN → Prop} {n : TreeN} {d : TreeN → TreeN}

theorem tick_dominates (l : TreeN) : L l (tick l) := by
  induction l with
  | nil => exact TreeN.le_refl _
  | cons c l ih =>
    cases c
    exact TreeN.PathLE.succ_le _ _
      (TreeN.le_trans ih (TreeN.le_trans (TreeN.le_succ _)
        (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))

theorem longer (d : TreeN → TreeN) (k l : TreeN) :
    Lt (s l) (distance d k (s l)) := by
  have ht : L (s l) (s (tick l)) := TreeN.PathLE.succ_le _ _ (tick_dominates l)
  have he : Lt (s l) (tick (s l)) :=
    TreeN.lt_of_le_of_lt ht (TreeN.lt_of_succ_le
      (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))
  exact TreeN.lt_of_lt_of_le he (TreeN.le_add _ _)

theorem shift_iff (p : N) (a : Bool) (k l i : TreeN) :
    deposit a (raw p (turn ideal k) i) = deposit a (turn ideal (k+l)) ↔ i = l := by
  have he : raw p (turn ideal k) l = turn ideal (k+l) := by
    rw [raw_port,turn,turn,turn,TreeN.add_comm k l,orbit_add,r173Rotation_mul_assoc]
  rw [← he,free_after]

/-- Calibrate the free rotor exactly at rank k. Even on this favourable
    initialization it disagrees at every later tag in either exact arm. -/
theorem free_mismatch (p : N) (a : Bool) (ha : aligned n d E)
    {k l t v : TreeN} (ht : ordinal E k t) (hv : ordinal E (k+s l) v) :
    ∃ i, s v = s t + i ∧ Lt (s l) i ∧
      deposit a (raw p (turn ideal k) i) ≠ deposit a (turn ideal (k+s l)) := by
  obtain ⟨_,rfl⟩ := (indexed n d ha _ _).mp ht
  obtain ⟨_,rfl⟩ := (indexed n d ha _ _).mp hv
  exact ⟨distance d k (s l),source_delay d k (s l),longer d k l,
    fun eq => TreeN.ne_of_lt (longer d k l) ((shift_iff p a k (s l) _).mp eq).symm⟩

def updates (x : TreeN → CSeq QStar) (t : TreeN) := digit (x t)

/-- Detector readout supplies the mask. Only the reader is switched.
    No dynamic feedback from that reader to the prepared train is assumed. -/
theorem from_detector (r : Setup p) (x : TreeN → CSeq QStar)
    (hx : ∀ t, mkR (x t) = level r (runAt r n d t))
    {k : TreeN} (hk : L (s k) n) :
    updates x (lead d k) = true ∧
    recover p (marked p (updates x) ideal (lead d k)) = turn ideal k ∧
    marked p (updates x) ideal (s (lead d k)) = journey p ideal (s k) ∧
    ∀ a, balance p (updates x) ideal a (lead d k) = acc a ideal k :=
  emitted p ideal (h:=updates x) (fun _ => Iff.rfl) (sampled r n d x hx) hk

end CNNA.PaperESync
