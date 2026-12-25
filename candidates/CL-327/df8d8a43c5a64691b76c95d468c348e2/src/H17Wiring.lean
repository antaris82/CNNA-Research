import WriterTerminal
import Live14Omega
import Det14Clock
import ServicePair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype CNNA.PaperELive CNNA.PaperELink
open CNNA.PaperETrigger CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperEWindow CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.PaperEClock (Setup Scheduled)
open CNNA.PaperEHerald (tailAt lead)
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
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r173RotationCoord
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
local notation "emit" => emittedPair m g K r n b
local notation "readB" => (fun v : C => CNNA.PaperEPadding.mode v true)

include hk hc
theorem actual_late_row {k : TreeN} (h : L (s k) sizeN) :
    CNNA.PaperEPadding.mode (emit (startAt+tailAt delay k)) true = lateB p k := by
    rw [output_eq,signed_output,trailing_out (source_schedule m g K n b hk hc) p h]
    rfl

theorem actual_early_row {k : TreeN} (h : L (s k) sizeN) :
    CNNA.PaperEPadding.mode (emit (startAt+lead delay k)) true = earlyB p k := by
    rw [output_eq,signed_output,leading_out (source_schedule m g K n b hk hc) p h]
    rfl

omit hk hc in
theorem flight_readB (t : TreeN) :
    arrival r (beam r emit (s (CNNA.PaperERadar.distance r true + t))) true = readB (emit t) := by
    exact flown r emit true t

theorem actual_two_rows (h : L (s two) sizeN) :
    let a := readB (emit (startAt+tailAt delay u))
    let b' := readB (emit (startAt+tailAt delay two))
    a*a ≠ b'*b' := by
    dsimp only
    have hu := TreeN.le_trans (show L (s u) (s two) from TreeN.le_succ _) h
    rw [actual_late_row m g K r n b hk hc hu,actual_late_row m g K r n b hk hc h]
    exact late_unequal p

variable (cB : Site) (bB : TreeN)
local notation "Q" => mode p cB.g.first cB.l o
local notation "O" => CNNA.Radiative.orbit p cB bB
local notation "P" => CNNA.LoadedContact.pulse p cB

theorem actual_fixed_wiring_obstruction (h : L (s two) sizeN)
    (rs rt pilot scale : F) (hr : rs ≠ 𝟘) (ht : rt ≠ 𝟘) (d e i j : TreeN) :
    let a := readB (emit (startAt+tailAt delay u))
    let q := readB (emit (startAt+tailAt delay two))
    ¬ (B p Q (O (P rs pilot (scale*a) d) (s (s d)+i)) = 𝟘 ∧
       B p Q (O (P rt pilot (scale*q) e) (s (s e)+j)) = 𝟘) := by
    dsimp only
    have hu := TreeN.le_trans (show L (s u) (s two) from TreeN.le_succ _) h
    rw [actual_late_row m g K r n b hk hc hu,actual_late_row m g K r n b hk hc h]
    exact no_fixed_late p cB bB rs rt pilot scale hr ht d e i j

end CNNA.RadiativeBridge
