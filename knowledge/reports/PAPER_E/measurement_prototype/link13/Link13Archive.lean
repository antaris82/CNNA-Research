import Link13Divider
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN

def separation (a : TreeN → TreeN) (k l : TreeN) := TreeN.diff (a k) (a (k+l))

theorem diff_of_eq {i j d : TreeN} (h : j = i+d) : TreeN.diff i j = d := by
  apply TreeN.add_left_cancel (k:=i)
  rw [h,TreeN.add_diff (TreeN.le_add _ _)]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K q n n)
variable (h : CNNA.PaperETrigger.Live.clean g (Prod.fst (system m g K q n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "counted" => CNNA.PaperEPilot.tally g endMonitor n o h
include hk h

theorem raw_next {k : TreeN} (hl : L (s (s k)) counted) :
    atRank (s k) = atRank k + stride atRank k ∧
    (stride atRank k = four ∨ stride atRank k = fiveN) := by
  obtain ⟨a,ha⟩ := (date_iff m g K q n hk h k _).mpr ⟨TreeN.le_trans (TreeN.le_succ _) hl,rfl⟩
  obtain ⟨b,hb⟩ := (date_iff m g K q n hk h (s k) _).mpr ⟨hl,rfl⟩
  rcases intervals m g K q n hk a b (by rw [ha,hb]) with e|e
  · have eq : atRank (s k) = atRank k + four := e.trans (TreeN.add_comm four _)
    have hm : Mx four four = four := TreeN.le_antisymm
      (TreeN.maxN_le (TreeN.le_refl _) (TreeN.le_refl _)) (TreeN.le_maxN_left _ _)
    rw [stride,diff_of_eq eq,hm]
    exact ⟨eq,Or.inl rfl⟩
  · have eq : atRank (s k) = atRank k + fiveN := e.trans (TreeN.add_comm fiveN _)
    have hm : Mx four fiveN = fiveN := TreeN.le_antisymm
      (TreeN.maxN_le (TreeN.le_succ _) (TreeN.le_refl _)) (TreeN.le_maxN_right _ _)
    rw [stride,diff_of_eq eq,hm]
    exact ⟨eq,Or.inr rfl⟩

theorem exact_pace (b k l : TreeN) (hl : L (s (k+l)) counted) :
    atRank (k+l) = atRank k + separation atRank k l ∧
    distance (plan atRank b) k l = divider b * separation atRank k l := by
  have aux : ∃ t, atRank (k+l) = atRank k + t ∧
      lead (plan atRank b) (k+l) = lead (plan atRank b) k + divider b*t := by
    induction l with
    | nil =>
      refine ⟨o,?_⟩
      change atRank (k+o) = _ ∧ lead _ (k+o) = _
      rw [TreeN.add_zero,TreeN.add_zero,TreeN.mul_zero,TreeN.add_zero]
      exact ⟨rfl,rfl⟩
    | cons j l ih =>
      cases j
      change L (s (k+s l)) counted at hl
      rw [TreeN.add_succ] at hl
      obtain ⟨t,ht,hu⟩ := ih (TreeN.le_trans (TreeN.le_succ _) hl)
      refine ⟨t+stride atRank (k+l),?_⟩
      change atRank (k+s l) = _ ∧ lead _ (k+s l) = _
      rw [TreeN.add_succ,(raw_next m g K q n hk h hl).1,next_lead,ht,hu,rate,
        TreeN.left_distrib,TreeN.add_assoc,TreeN.add_assoc]
      exact ⟨rfl,rfl⟩
  obtain ⟨t,ht,hu⟩ := aux
  rw [separation,diff_of_eq ht]
  have e := CNNA.PaperEHerald.source_delay (plan atRank b) k l
  rw [hu,← TreeN.succ_add] at e
  exact ⟨ht,TreeN.add_left_cancel e.symm⟩

end CNNA.PaperELink
