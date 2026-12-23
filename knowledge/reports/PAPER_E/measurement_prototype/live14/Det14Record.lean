import Det14Witness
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

open CNNA.NullScreen CNNA.PaperELink
open CNNA.PaperEPrototype (ideal)
open CNNA.PaperEPilot (system gain)
local notation "dev" => CNNA.PaperESource.Machine
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "block" => CNNA.PaperETrain.tick
local notation "four" => s (s (s u))
variable {c : Site} (m : dev p c) (g : FFLateralSite) (K : F) (n b : TreeN)
local notation "both" => stations m g K r n b
local notation "sample" => sampleAt m g K r n b
local notation "gen" => raw m g K n b
local notation "live" => runLive m g K r n b

variable (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : PaperETrigger.Live.clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
include hk h

theorem record_origin (hg : PaperEClock.gain r) (i : Bool)
    (Λ : Lorentz) (z : V) {e t a : TreeN} (he : Echo r i e)
    (ht : L t (variableBudget r.a r.b sizeN delay))
    (hr : Stored p r.g (slot p r.g a ((both (startAt+t)).used i))) :
    let b' := both (startAt+t)
    ∃ k y, L (s k) sizeN ∧ lt y four ∧
      (∀ j, backdate i Λ z e a b' = num (s (startAt+elapsed delay j)) ↔ j=block k+y) ∧
      output m g K b (live (startAt+elapsed delay (block k))).loop = PaperEPrototype.turn ideal k ∧
      read p r.c i a b'.wire = side (sample (startAt+elapsed delay (block k+y))) i ∧
      read p r.c i a b'.wire ≠ 𝟘 := by
  have ht' := receivers m g K r n b hk h hg.1
  rw [stored_transfer r ht' i ht a] at hr
  obtain ⟨j,hj,hv,hn,_⟩ := PaperERadar.decode r sizeN delay i hg ht hr
  obtain ⟨k,y,hl,hy,hpos⟩ := block_of hj
  subst j
  let v' := elapsed delay (block k+y)
  have heq : startAt+t = s (distance r i+(startAt+v'))+a := by
    change t = distance r i+(s v'+a) at hv
    rw [hv,← TreeN.add_assoc (distance r i),← TreeN.add_assoc startAt,
        ← TreeN.add_assoc startAt,TreeN.add_comm startAt (distance r i),
        TreeN.add_assoc (distance r i),TreeN.add_succ,TreeN.add_succ]
  have hb := TreeN.le_trans (TreeN.add_le_add_left startAt ht) (funded m g K n b hk h r)
  rw [heq] at hb
  have hw := flight_stamp r m g K n b i (startAt+v') a hb Λ z he
  dsimp only at hw
  rw [← heq] at hw
  refine ⟨k,y,hl,hy,?_,?_,hw.1,?_⟩
  · intro j
    constructor
    · intro h'
      have ee := TreeR.natR_injective (h'.symm.trans hw.2)
      have hd := congrArg (pointer delay) (TreeN.add_left_cancel (List.cons.inj ee).2)
      rw [point_end,point_end] at hd
      exact congrArg Prod.fst hd
    · intro hj'
      rw [hj']
      exact hw.2
  · rw [factor]
    exact (source_schedule m g K n b hk h).rise k hl
  · exact fun hz => hn (((origin_sample m g K r n b hk h v' i).symm.trans hw.1.symm).trans hz)

end CNNA.PaperELive
