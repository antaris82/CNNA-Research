import EchoCalibration
import H17Wiring
import Det14Witness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperERadar CNNA.PaperESpace CNNA.PaperEPadding CNNA.OmegaCellTreeN
open CNNA.PaperELive CNNA.PaperELink CNNA.PaperETrigger CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperEPilot CNNA.PaperEWindow
open CNNA.PaperEClock (Setup)
open CNNA.PaperETrigger.Live (clean)
open CNNA.PaperEHerald (tailAt lead)
open CNNA.SixArm (Site)

namespace CNNA.EchoReceiver

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
local notation "side" => CNNA.PaperEPadding.mode
local notation "len" => CNNA.PaperERadar.distance
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p)

theorem joint_at_station (i : Bool) (x : H p) (h : station r i ≠ station r (!i)) :
    cell p r.c (jointGate r x) (station r i) = r173RotationMul quarter (cell p r.c x (station r i)) := by
  cases i
  · rw [Bool.not_false] at h
    rw [jointGate,transparent r _ _ h,CNNA.PaperERadar.visible]
  · rw [Bool.not_true] at h
    rw [jointGate,CNNA.PaperERadar.visible,transparent r _ _ h]

private theorem quarter_fixed (v : C) (h : r173RotationMul quarter v = v) : v = (𝟘,𝟘) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change 𝟘*v.1 + -(𝟙*v.2) = v.1 at hx
  change 𝟙*v.1 + 𝟘*v.2 = v.2 at hy
  rw [zero_mul,one_mul,zero_add] at hx
  rw [zero_mul,one_mul,add_zero] at hy
  rw [← hy] at hx
  have e : v.1+v.1 = 𝟘 := by
    calc
      _ = -v.1+v.1 := congrArg (fun z : F => z+v.1) hx.symm
      _ = _ := neg_add_cancel _
  have he := congrArg (fun x : F => x*c109Half) e
  rw [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at he
  exact Prod.ext he (hy.symm.trans he)

theorem joint_not_transparent (i : Bool) (x : H p) (h : station r i ≠ station r (!i))
    (eq : cell p r.c (jointGate r x) (station r i) = cell p r.c x (station r i)) : arrival r x i = 𝟘 := by
  rw [joint_at_station r i x h] at eq
  rw [arrival,quarter_fixed _ eq]
  cases i <;> rfl

theorem true_input (f : TreeN → C) (i : Bool) (t : TreeN) :
    arrival r (inject r (caught r f t) (f t)) i = arrival r (beam r f (s t)) i := by
  have h := input_cone r f t o
  simp only [TreeZ.ofN_zero,neg_zero,add_zero] at h
  cases i
  · unfold arrival cell probe
    rw [add_zero]
    exact h.2
  · exact h.1

variable {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F) (n b : TreeN)
local notation "emit" => emittedPair m g K r n b

def incomingAt (i : Bool) (t : TreeN) : H p :=
    inject r (caught r emit (len r i+t)) (emit (len r i+t))

theorem actual_input (i : Bool) (t : TreeN) : arrival r (incomingAt r m g K n b i t) i = side (emit t) i := by
  rw [incomingAt,true_input,flown]

theorem actual_mirror_obstruction (i : Bool) (t : TreeN) (hd : len r (!i) ≠ o)
    (hn : side (emit t) i ≠ 𝟘) :
    cell p r.c (jointGate r (incomingAt r m g K n b i t)) (station r i) ≠ cell p r.c (incomingAt r m g K n b i t) (station r i) := by
  intro e
  exact hn ((actual_input r m g K n b i t).symm.trans (joint_not_transparent r i _ (station_disjoint r i hd) e))

variable (hk : ofQ (gain n) ≤ K)
variable (hc : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "monitor" => Prod.fst (system m g K ideal n n)
local notation "atRank" => date g monitor n hc
local notation "sizeN" => CNNA.PaperEPilot.tally g monitor n o hc
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)

include hk hc in
theorem actual_two_slot_obstruction (h : L (s two) sizeN) (hd : len r false ≠ o) :
    let t := startAt+tailAt delay u
    let v := startAt+tailAt delay two
    let x := incomingAt r m g K n b true t
    let y := incomingAt r m g K n b true v
    ¬ (cell p r.c (jointGate r x) (station r true) = cell p r.c x (station r true) ∧
       cell p r.c (jointGate r y) (station r true) = cell p r.c y (station r true)) := by
  dsimp only
  intro e
  have h₁ := joint_not_transparent r true _ (station_disjoint r true hd) e.1
  have h₂ := joint_not_transparent r true _ (station_disjoint r true hd) e.2
  rw [actual_input] at h₁ h₂
  have hx := CNNA.RadiativeBridge.actual_two_rows m g K r n b hk hc h
  dsimp only at hx
  rw [h₁,h₂] at hx
  exact hx rfl

theorem stored_slot (i : Bool) (t age : TreeN) (h : L (s (len r i+t)+age) (reserve r n b)) :
    let state := instruments m g K r n b (s (len r i+t)+age)
    CNNA.PaperECapture.read p r.c i age state.wire = side (emit t) i ∧ CNNA.PaperEClock.ticks state i = s (len r i+t)+age := by
  dsimp only
  rw [instrument_eq,output_eq]
  exact ⟨actual_signed r m g K n b i t age h,duration_state r m g K n b i h⟩

theorem paired_echo_iff (i : Bool) (hd : len r false ≠ o) (he : len r true ≠ o) {t : TreeN}
    (hp : TreeN.PathLT o t) (ht : L t (len r i+len r i)) :
    side (cell p r.c (pairedProbe r 𝟙 𝟙 t) r.z) (!i) ≠ 𝟘 ↔ t = len r i+len r i := by
  rw [paired_first_return r i 𝟙 𝟙 hd he hp ht]
  split
  · rename_i h
    refine ⟨fun _ => h,fun _ => ?_⟩
    have hn : (𝟙 : F) ≠ 𝟘 := by intro e; exact TreeR.lt_irrefl _ (e ▸ (TreeR.zero_lt_one (K:=QStar)))
    cases i
    · intro e
      have q := congrArg Neg.neg e
      change -(-(𝟙 : F)) = -𝟘 at q
      rw [neg_neg,neg_zero] at q
      exact hn q
    · exact hn
  · rename_i h
    exact ⟨fun e => False.elim (e rfl),fun e => False.elim (h e)⟩

theorem corrected_native_slot (i : Bool) (t age : TreeN) (h : L (s (len r i+t)+age) (reserve r n b)) :
    let state := instruments m g K r n b (s (len r i+t)+age)
    CNNA.PaperECapture.read p r.c i age state.wire = side (emit t) i ∧
      num (CNNA.PaperEClock.ticks state i) + -num age + -num (len r i) = num (s t) := by
  dsimp only
  have hh := stored_slot r m g K n b i t age h
  exact ⟨hh.1,by rw [hh.2,natR_add,add_assoc (num (s (len r i+t))) (num age),add_neg_cancel,add_zero,← TreeN.add_succ,natR_add,add_comm (num (len r i)),add_assoc,add_neg_cancel,add_zero]⟩

end CNNA.EchoReceiver
