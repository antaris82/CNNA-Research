import Pilot12Clock
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperEPilot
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

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

open CNNA.PaperEClock (Setup runAt coverage paced Scheduled)
open CNNA.PaperEPadding (gaps)
open CNNA.PaperELag.Long (reach)
open CNNA.PaperEHerald (Counts margin)
open CNNA.PaperETrigger.Live (clean bench)

theorem experiment (r : Setup p) (j : FFLateralSite) {e : F} (he : margin e)
    (hg : CNNA.PaperEClock.gain r) (hκ : 𝟙 < r.κ) :
    ∃ w : F, 𝟘 ≤ w ∧ 𝟙 < w*lower e ∧
      ∀ k, ∃ l, ∀ b, L l b →
        let z := coverage b reach
        ∃ n, L n (s (CNNA.PaperEPrototype.five*z)) ∧ ∃ d₀,
          ∀ K, ofQ (gain n) ≤ K →
          let v := system m g K ideal n n
          ∃ h : clean g v.1 n o, tally g v.1 n o h = z ∧ ∀ goal,
            let d := paced (gaps d₀) goal
            let a := bench r d (packets p c v.2 (tally g v.1 n o h) o)
            a = actual m g z r d ∧ Scheduled r z d ∧
            ∀ y, errorBound m g z r d y e →
              Counts r b d (marked m g z r d j w y) k := by
  obtain ⟨w,hw,hf,hs⟩ := one_gain m g r j he hg hκ
  refine ⟨w,hw,hf,fun k => ?_⟩
  obtain ⟨l,hl⟩ := hs k
  refine ⟨l,fun b hb => ?_⟩
  obtain ⟨d₀,hd⟩ := hl b hb
  obtain ⟨n,hn,hu⟩ := build m g (coverage b reach)
  refine ⟨n,hn,d₀,fun k hk => ?_⟩
  obtain ⟨h,hc,ha⟩ := hu k hk
  refine ⟨h,hc,fun goal => ?_⟩
  exact ⟨(ha r _).trans (common_state m g _ r _).symm,(hd goal).1,
    fun y hy => ((hd goal).2 y hy).2⟩

end CNNA.PaperEPilot
