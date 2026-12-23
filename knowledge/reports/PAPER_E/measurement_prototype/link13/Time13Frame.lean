import Time13Decode

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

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


open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration
local notation "P" => CNNA.PaperEActivation.price
local notation "T" => CNNA.PaperERegeneration.tape
local notation "Ready" => ffDRPPhaseReady
local notation "inp" => CNNA.PaperEClock.inlet
local notation "duration₀" => CNNA.PaperEPadding.clock
local notation "shots" => CNNA.PaperETrain.tick

variable (n : TreeN) (d : TreeN → TreeN) (i : Bool)


open CNNA.NullScreen
local notation "coord" => CNNA.PaperESpace.frame
local notation "half" => c109Half


def radius (e : TreeN) := half * num e

theorem measured {e : TreeN} (he : Echo r i e) :
    radius e = num (distance r i) := by
  rw [radius,(echo_iff r i e).mp he,natR_add,PaperEPrototype.half_cancel]
  rfl

def signed (i : Bool) (x : F) := if i then x else -x

def probeDate (Λ : Lorentz) (z : V) (x t : F) := coord Λ z (line x t)

theorem legs (i : Bool) (Λ : Lorentz) (z : V) (x : F) :
    let A := probeDate Λ z 𝟘 𝟘
    let M := probeDate Λ z (signed i x) x
    let C₀ := probeDate Λ z 𝟘 (x+x)
    interval A M = 𝟘 ∧ interval M C₀ = 𝟘 ∧ interval A C₀ = (x+x)*(x+x) ∧
    metric (delta z M) (Λ.run unitTime) = x := by
  dsimp only [probeDate]
  rw [covariance,covariance,covariance,PaperESpace.axial,PaperESpace.axial,PaperESpace.axial,
    PaperESpace.frame,remove_origin,observer]
  cases i <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,neg_zero,zero_add,add_zero,
    neg_neg,add_assoc,add_neg_cancel,mul_zero,zero_mul,line,eq_self, and_self]

theorem radar (Λ : Lorentz) (z : V) {e : TreeN} (he : Echo r i e) :
    let A := probeDate Λ z 𝟘 𝟘
    let M := probeDate Λ z (signed i (radius e)) (radius e)
    let C₀ := probeDate Λ z 𝟘 (num e)
    interval A M = 𝟘 ∧ interval M C₀ = 𝟘 ∧ interval A C₀ = num e*num e ∧
      metric (delta z M) (Λ.run unitTime) = num (distance r i) := by
  dsimp only
  rw [measured r i he,(echo_iff r i e).mp he,natR_add]
  exact legs i Λ z (num (distance r i))

def timeAt (Λ : Lorentz) (z : V) (e : TreeN) (x : Bench p) :=
  metric (delta z (samplePoint Λ z (signed i (radius e)) i x)) (Λ.run unitTime)

def backdate (Λ : Lorentz) (z : V) (e a : TreeN) (x : Bench p) :=
  timeAt i Λ z e x + -radius e + -num a

theorem to_source (Λ : Lorentz) (z : V) {e : TreeN} (he : Echo r i e)
    {t v a : TreeN} (ht : L t (variableBudget r.a r.b n d))
    (hv : t = distance r i + (v + a)) :
    backdate i Λ z e a (runAt r n d t) = num v := by
  rw [backdate,timeAt,samplePoint,PaperESpace.frame,remove_origin,observer,
    (read_clock r n d ht i).1,measured r i he,hv]
  change num (distance r i+(v+a)) + -num (distance r i) + -num a = num v
  rw [natR_add,add_right_comm (num (distance r i)),add_neg_cancel,zero_add,natR_add,add_assoc,add_neg_cancel,add_zero]

theorem from_record (hg : PaperEClock.gain r) (Λ : Lorentz) (z : V) {e : TreeN}
    (he : Echo r i e) {t a : TreeN} (ht : L t (variableBudget r.a r.b n d))
    (hr : Stored p r.g (record r n d i t a)) :
    ∃ j, L (s j) (shots n) ∧
      backdate i Λ z e a (runAt r n d t) = num (s (duration₀ d j)) ∧
      emitted r n d i (s (duration₀ d j)) ≠ 𝟘 ∧
      ∀ k, backdate i Λ z e a (runAt r n d t) = num (s (duration₀ d k)) → k=j := by
  obtain ⟨j,hj,hv,hne,_⟩ := decode r n d i hg ht hr
  have hh := to_source r n d i Λ z he ht hv
  refine ⟨j,hj,hh,hne,fun k h => ?_⟩
  have hk := TreeR.natR_injective (h.symm.trans hh)
  have he' := congrArg (pointer d) (List.cons.inj hk).2
  rw [point_end,point_end] at he'
  exact congrArg Prod.fst he'

theorem first_bank (hn : L u n) (Λ : Lorentz) (z : V) {e t : TreeN} (he : Echo r i e)
    (ht : FirstBank r n d i t) :
    backdate i Λ z e o (runAt r n d t) = num (s (duration₀ d TreeN.two)) := by
  rw [(first_iff r n d hn i t).mp ht]
  apply to_source r n d i Λ z he (pilot_saved r n d hn i)
  rw [TreeN.add_zero];rfl

end CNNA.PaperERadar
