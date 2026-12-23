import Time13Trace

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


theorem dark_slot (a k : TreeN) :
    slot p r.g a (emptySlots r k) = Ready p r.g := by
  induction a generalizing k with
  | nil => cases k <;> rfl
  | cons c a ih =>
    cases k with
    | nil => rfl
    | cons h j => exact ih j

theorem unused_slot {a : TreeN} (xs : List (H p)) (k : TreeN) (hx : L (depth p xs) a) :
    slot p r.g a (xs ++ emptySlots r k) = Ready p r.g := by
  induction xs generalizing a with
  | nil => exact dark_slot r _ _
  | cons x xs ih =>
    cases a with
    | nil => exact False.elim (TreeN.not_lt_zero _ (TreeN.lt_of_succ_le hx))
    | cons c t =>
      cases c
      exact ih (a:=t) (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hx))

theorem dark_not_stored : ¬ Stored p r.g (Ready p r.g) := by
  intro h
  have he := stored_lamp p r.g h (ready_energy p r.g)
  rw [lamp_ready] at he
  have hh := TreeR.zero_lt_one (K:=QStar)
  rw [he] at hh
  exact TreeR.lt_irrefl _ hh

def record (t a : TreeN) := slot p r.g a ((runAt r n d t).used i)

theorem origin (hg : PaperEClock.gain r) {t a : TreeN}
    (ht : L t (variableBudget r.a r.b n d))
    (hr : Stored p r.g (record r n d i t a)) :
    ∃ v, t = distance r i + (s v + a) ∧ emitted r n d i (s v) ≠ 𝟘 := by
  rcases TreeN.le_or_lt t (distance r i) with h|h
  · rw [record,used_tape r n d i ht,startup r n d i hg.1 h,dark_slot] at hr
    exact False.elim (dark_not_stored r hr)
  obtain ⟨k,rfl⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
  rcases TreeN.le_or_lt k a with ha|ha
  · rw [record,(receiver r n d i hg.1 ht).1,unused_slot] at hr
    · exact False.elim (dark_not_stored r hr)
    · rw [localTape,depth_tape]; exact ha
  obtain ⟨v,hv⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt ha)
  rw [TreeN.add_comm,TreeN.add_succ,← TreeN.succ_add] at hv
  subst k
  refine ⟨v,rfl,fun he => ?_⟩
  change Stored p r.g (storedAt r n d i v a) at hr
  rw [history r n d i hg.1 ht,no_spurious r n d i hg he a] at hr
  exact dark_not_stored r hr

theorem decode (hg : PaperEClock.gain r) {t a : TreeN}
    (ht : L t (variableBudget r.a r.b n d))
    (hr : Stored p r.g (record r n d i t a)) :
    ∃ j, L (s j) (shots n) ∧ t = distance r i + (s (duration₀ d j) + a) ∧
      emitted r n d i (s (duration₀ d j)) ≠ 𝟘 ∧
      record r n d i t a = PaperERegeneration.orbit p r.g r.κ (born r n d i (duration₀ d j)) a := by
  obtain ⟨v,hv,he⟩ := origin r n d i hg ht hr
  rcases classified r n d i v with h | ⟨j,hj,hk,_⟩
  · exact False.elim (he h)
  subst v
  subst t
  exact ⟨j,hk,rfl,he,history r n d i hg.1 ht⟩

theorem date_inj {t a j k : TreeN}
    (hj : t = distance r i + (s (duration₀ d j) + a))
    (hk : t = distance r i + (s (duration₀ d k) + a)) : j=k := by
  have e := TreeN.add_right_cancel (TreeN.add_left_cancel (hj.symm.trans hk))
  have hh := congrArg (pointer d) (List.cons.inj e).2
  rw [point_end,point_end] at hh
  exact congrArg Prod.fst hh

end CNNA.PaperERadar
