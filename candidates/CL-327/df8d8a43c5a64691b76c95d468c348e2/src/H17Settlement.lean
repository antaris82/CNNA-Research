import H17Wiring
import SettledRows

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperEPrototype CNNA.PaperELimit CNNA.PaperETemporal
open CNNA.PaperELive CNNA.PaperELink CNNA.IntrinsicCounter
open CNNA.PaperETrigger CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperEWindow
open CNNA.PaperEClock (Setup Scheduled)
open CNNA.PaperEHerald (tailAt lead)
open CNNA.PaperETrigger.Live (clean)
open CNNA.PaperEActivation (Bench)
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open LocalStar.Rootless.PortBridge

namespace CNNA.RadiativeBridge
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "L" => TreeN.PathLE
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem initial_counts : (book false false o).1 = o ∧ (book true false o).1 = o := by
    change (run 𝟘 weight (s o)).1 = o ∧ (run 𝟘 counterWeight (s o)).1 = o
    rw [zero_first.1,zero_first.2]
    exact ⟨rfl,rfl⟩

theorem b_picks : pick true u = o ∧ pick true two = u ∧ pick true (s two) = two := by
    rw [pick_run,pick_run,pick_run]
    exact ⟨initial_counts.2,two_late_marks.2.1,two_late_marks.2.2.2⟩

theorem b_fires (p : N) : fires p ideal true u ∧ fires p ideal true two := by
    have h := limit_prototype p u
    have h₁ := (h.2.2 o (TreeN.zero_le _)).2 true
    have h₂ := (h.2.2 u (TreeN.le_refl _)).2 true
    refine ⟨?_,?_⟩
    · apply (signal_iff p ideal true u h.1 h₁.2.1 h₁.2.2.1).mpr
      rw [b_picks.1,b_picks.2.1,TreeN.zero_add]
    · apply (signal_iff p ideal true two h.1 h₂.2.1 h₂.2.2.1).mpr
      rw [b_picks.2.1,b_picks.2.2]
      rfl

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN) (δ : TreeN) (v : TreeN → Bench p)
variable (ht : Tracks r n d δ v) (hs : Scheduled r n d)

include ht hs in
theorem two_actual_exclusive (h : L (s two) n) :
    rise r d δ v true o ∧ ¬ rise r d δ v false o ∧
    rise r d δ v true u ∧ ¬ rise r d δ v false u := by
    have h₀ : L (s (s o)) n := TreeN.le_trans (TreeN.le_succ two) h
    have hb₀ := (rise_iff r n d δ v ht hs true h₀).mpr (b_fires p).1
    have hb₁ := (rise_iff r n d δ v ht hs true h).mpr (b_fires p).2
    have ha₀ := live_exclusive r n d δ v ht hs h₀
    have ha₁ := live_exclusive r n d δ v ht hs h
    refine ⟨hb₀,?_,hb₁,?_⟩
    · rcases ha₀ with h|h
      · exact False.elim (h.2 hb₀)
      · exact h.1
    · rcases ha₁ with h|h
      · exact False.elim (h.2 hb₁)
      · exact h.1

variable {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F) (b : TreeN)
variable (hk : ofQ (gain n) ≤ K)
variable (hc : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "monitor" => Prod.fst (system m g K ideal n n)
local notation "atRank" => date g monitor n hc
local notation "sizeN" => CNNA.PaperEPilot.tally g monitor n o hc
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
local notation "dev" => instruments m g K r n b
local notation "emit" => emittedPair m g K r n b

include hk hc in
theorem installed_two_records (hr : 𝟘 ≤ r.K) (hs' : Scheduled r sizeN delay) (h : L (s two) sizeN) :
    rise r delay startAt dev true o ∧ ¬ rise r delay startAt dev false o ∧
    rise r delay startAt dev true u ∧ ¬ rise r delay startAt dev false u := by
    rw [instrument_eq]
    exact two_actual_exclusive r sizeN delay startAt _ (receivers m g K r n b hk hc hr) hs' h

end CNNA.RadiativeBridge
