import Det14Step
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

private theorem next (b : TreeN) : Z (s b) = Z b+𝟙 := by
  rw [← TreeZ.ofN_one,← TreeZ.ofN_add,show TreeN.one = s o from rfl,TreeN.add_succ,TreeN.add_zero]

private theorem distinct (j k : TreeZ) (b : TreeN) :
    j+ -Z (s b) ≠ j ∧ k+Z (s b) ≠ k := by
  have h : Z (s b) ≠ 𝟘 := by
    intro he
    rw [← TreeZ.ofN_zero] at he
    exact TreeN.succ_ne_zero b (TreeZ.ofN_injective he)
  constructor
  · intro he
    have hn := CRing.add_left_cancel (he.trans (CSR.add_zero _).symm)
    have hh := congrArg Neg.neg hn
    rw [neg_neg,neg_zero] at hh
    exact h hh
  · intro he
    exact h (CRing.add_left_cancel (he.trans (CSR.add_zero _).symm))

theorem input_cone (f : TreeN → C) (t b : TreeN) :
    let j := station r true
    let k := station r false
    let y := inject r (caught r f t) (f t)
    let z := beam r f (s t)
    B p y (right p r.c (j+ -Z b)) = B p z (right p r.c (j+ -Z b)) ∧
    B p y (left p r.c (k+Z b)) = B p z (left p r.c (k+Z b)) := by
  induction t generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons h t ih =>
    cases h
    let j := station r true
    let k := station r false
    have d := distinct j k b
    have he := off p r.c (fun x => inject r x (f t)) j k (caught r f t)
    have h₁ := (he _).1 d.1
    have h₂ := (he _).2 d.2
    have hw := ih (s b)
    dsimp only at hw
    rw [next,neg_add,← add_assoc,← add_assoc] at hw
    rw [next,neg_add,← add_assoc] at h₁
    rw [next,← add_assoc] at h₂
    have v := ballistic_step r.hh (caught r f (s t)) (j+ -Z b) (k+Z b)
    have w := ballistic_step r.hh (beam r f (s t)) (j+ -Z b) (k+Z b)
    have h' := v.1.trans (h₁.trans (hw.1.trans w.1.symm))
    have h'' := v.2.trans (h₂.trans (hw.2.trans w.2.symm))
    change B p (inject r (caught r f (s t)) (f (s t))) (right p r.c (j+ -Z b)) =
      B p (beam r f (s (s t))) (right p r.c (j+ -Z b)) ∧
      B p (inject r (caught r f (s t)) (f (s t))) (left p r.c (k+Z b)) =
      B p (beam r f (s (s t))) (left p r.c (k+Z b))
    rw [beam_step r f (s t)]
    unfold inject
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
       omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h',h'']
    exact ⟨rfl,rfl⟩

theorem signed_write (f : TreeN → C) (i : Bool) (t : TreeN) :
    read p r.c i o (caught r f (s t)) = arrival r (beam r f (s t)) i := by
  have hw := recordStep_write p r.c (fun x => inject r x (f t)) (station r true)
    (station r false) (caught r f t)
  have hc := input_cone r f t o
  simp only [TreeZ.ofN_zero,neg_zero,add_zero] at hc
  cases i
  · unfold arrival cell probe
    rw [CSR.add_zero]
    exact hw.2.trans hc.2
  · exact hw.1.trans hc.1

end CNNA.PaperELive
