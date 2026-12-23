import Time13Shift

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

set_option maxHeartbeats 220000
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


local notation "ideal" => CNNA.PaperEPrototype.ideal
local notation "trainAt" => CNNA.PaperESpace.stream
local notation "ch" => CNNA.PaperETrain.dose
open CNNA.PaperECapture CNNA.PaperETracking

theorem pointer_date (t : TreeN) :
    t + (pointer d t).2 = duration₀ d (pointer d t).1 := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    change s t + (pointer d (s t)).2 = duration₀ d (pointer d (s t)).1
    rw [point_next]
    rcases h : pointer d t with ⟨j,_|⟨b,v⟩⟩ <;> rw [h] at ih
    · change t+o = duration₀ d j at ih
      rw [TreeN.add_zero] at ih
      change s t + d j = s (duration₀ d j) + d j
      rw [ih]
    · cases b
      change t+s v = duration₀ d j at ih
      change s t+v = duration₀ d j
      rw [TreeN.succ_add,← TreeN.add_succ,ih]

theorem classified (v : TreeN) :
    emitted r n d i (s v) = 𝟘 ∨
    ∃ j, v = duration₀ d j ∧ L (s j) (shots n) ∧
      emitted r n d i (s v) = side (trainAt p ideal n (s j)) i := by
  have as_wire (t : TreeN) : emitted r n d i t =
      side (cell p r.c (travel r.T (train p r.c (duration₀ d (shots n))
         (paddedStream d (trainAt p ideal n))) t) 𝟘) i := by
    have e := shift_read r.hh r.z (duration₀ d (shots n)) (paddedStream d (trainAt p ideal n)) t 𝟘
    rw [add_zero] at e
    exact congrArg (fun x => side x i) e
  rw [as_wire]
  rcases TreeN.le_or_lt (s v) (duration₀ d (shots n)) with h|h
  · rw [PaperEFront.source r.hh _ h]
    change side (paddedStream d (trainAt p ideal n) (UnitChild.only :: v)) i = 𝟘 ∨ _
    rw [paddedStream]
    rcases he : pointer d v with ⟨j,_|⟨b,u'⟩⟩
    · have hp := pointer_date d v
      rw [he] at hp
      change v+o = duration₀ d j at hp
      rw [TreeN.add_zero] at hp
      have hj : L (s j) (shots n) := by
        rcases TreeN.le_or_lt (shots n) j with hl|hl
        · have hs := TreeN.le_trans h (clock_mono d hl)
          rw [← hp] at hs
          exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_of_succ_le hs))
        exact TreeN.succ_le_of_lt hl
      refine Or.inr ⟨j,hp,hj,?_⟩
      rw [hp,at_tick]
    · left;cases i <;> rfl
  · left;rw [PaperEFront.source_out r.hh _ h];cases i <;> rfl

include r in
theorem source_bound {j : TreeN} (hj : L (s j) (shots n)) :
    ch (side (trainAt p ideal n (s j)) i) ≤ P := by
  have hc : Captures p r.c ideal n (routed p r.c r.T r.z r.a r.b) r.z i (path r.a r.b i) := by
    apply capture r.hh
    cases i
    · exact simultaneous ideal n r.hh r.z false r.a
    · exact simultaneous ideal n r.hh r.z true r.b
  let Y := signal p r.c r.T r.z r.a r.b (shots n) (trainAt p ideal n) i
  let t := path r.a r.b i + j
  have hu : Y (s t) ≤ Y t + ceiling ideal := ((drive_window hc).2 t).2
  have hs : Y (s t) = ch (side (trainAt p ideal n (s j)) i) + Y t :=
    arrives r.hh r.z r.a r.b _ i hj
  rw [hs,add_comm (Y t)] at hu
  have he := TreeR.add_le_add_right (-Y t) hu
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at he
  exact TreeR.le_trans he (TreeR.le_of_lt ceiling_lt)

theorem bounded_input (v : TreeN) :
    fluence r n d i (s v) ≤ fluence r n d i v + P := by
  have h : ch (emitted r n d i (s v)) ≤ P := by
    rcases classified r n d i v with h | ⟨j,_,hj,h⟩
    · rw [h,PaperETrain.dose,zero_mul,zero_mul]
      exact TreeR.le_of_lt price_pos
    rw [h]
    exact source_bound r n i hj
  rw [add_comm _ P]
  exact TreeR.add_le_add_right _ h

theorem no_spurious (hg : PaperEClock.gain r) {v : TreeN} (hv : emitted r n d i (s v) = 𝟘) (a : TreeN) :
    PaperERegeneration.orbit p r.g r.κ (born r n d i v) a = Ready p r.g := by
  have h := PaperECompletion.lamp_floor p r.g r.κ hg.1 hg.2 (fluence r n d i) rfl
    (bounded_input r n d i) v
  have hz : fluence r n d i (s v) = fluence r n d i v := by
    change ch (emitted r n d i (s v)) + fluence r n d i v = _
    rw [hv,PaperETrain.dose,zero_mul,zero_mul,zero_add]
  let m := mass p r.g (localTape r n d i v)
  have he : fluence r n d i (s v) ≤ (m+𝟙)*P := by
    rw [hz,right_distrib,one_mul]
    exact h
  have hy := TreeR.add_le_add_right (-((m+𝟙)*P)) he
  rw [add_neg_cancel] at hy
  have hx := TreeR.mul_le_mul_of_nonneg_left hg.1 hy
  rw [mul_zero] at hx
  have hc : born r n d i v = Ready p r.g := contact_ready p r.g _ _ hx
  induction a with
  | nil => exact hc
  | cons c a ih =>
    rw [PaperERegeneration.orbit,ih,renew_dark]

end CNNA.PaperERadar
