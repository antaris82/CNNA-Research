import ReleaseBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype CNNA.PaperELive CNNA.PaperELink
open CNNA.PaperETrigger CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperEWindow
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.PaperEClock (Setup Scheduled)
open CNNA.PaperEHerald (tailAt)
open CNNA.PaperETrigger.Live (clean)
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)

namespace CNNA.RadiativeBridge
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "B" => omegaHaarCompletion_pair
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN) (hk : ofQ (gain n) ≤ K)
variable (hc : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "monitor" => Prod.fst (system m g K ideal n n)
local notation "atRank" => date g monitor n hc
local notation "sizeN" => CNNA.PaperEPilot.tally g monitor n o hc
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
local notation "dev" => instruments m g K r n b
local notation "emit" => emittedPair m g K r n b

variable (cB : Site) (bB : TreeN)
local notation "Q" => mode p cB.g.first cB.l o
local notation "O" => CNNA.Radiative.orbit p cB bB
local notation "P" => CNNA.LoadedContact.pulse p cB

include hk hc
theorem fixed_installation_impossible (hrg : 𝟘 ≤ r.K) (hs : Scheduled r sizeN delay)
    (h : L (s two) sizeN) (rs rt pilot scale : F) (hr : rs ≠ 𝟘) (ht : rt ≠ 𝟘)
    (d e i j : TreeN) :
    let a := CNNA.PaperEPadding.mode (emit (startAt+tailAt delay u)) true
    let q := CNNA.PaperEPadding.mode (emit (startAt+tailAt delay two)) true
    ¬ ((rise r delay startAt dev true o ↔
          B p Q (O (P rs pilot (scale*a) d) (s (s d)+i)) = 𝟘) ∧
       (rise r delay startAt dev true u ↔
          B p Q (O (P rt pilot (scale*q) e) (s (s e)+j)) = 𝟘)) := by
    dsimp only
    intro hh
    have he := installed_two_records r n m g K b hk hc hrg hs h
    exact actual_fixed_wiring_obstruction m g K r n b hk hc cB bB h rs rt pilot scale hr ht d e i j
      ⟨hh.1.mp he.1,hh.2.mp he.2.2.1⟩

end CNNA.RadiativeBridge
