import Phase3_0271.Gate
import Phase3_0271.TrainTail
import Phase3_0271.FrontShift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperETrain CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local notation "U" => r173RotationOne
local notation "D" => ffDRPRecordCoordinates
local notation "g" => apparatus

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site) (q : C) (n : TreeN)

def stream (t : TreeN) : C :=
  (D p g (state p q n t) true o, D p g (state p q n t) false o)

def launchAt (j : Z) := shifted p c j (tick n) (stream p q n)

def out (T : H p → H p) (j w : Z) (i : Bool) (t : TreeN) : F :=
  let v := cell p c (travel T (launchAt p c q n j) t) w
  if i then v.1 else v.2

def port (j : Z) (i : Bool) (a : TreeN) := if i then j+zN a else j+ -zN a

def matchesAt (T : H p → H p) (j w : Z) (i : Bool) (a : TreeN) : Prop :=
  ∀ t, out p c q n T j w i t = PacketAge.sample p g (state p q n t) i a

private theorem past {t : TreeN} (ht : TreeN.PathLT (tick n) t) (i : Bool) :
    D p g (state p q n t) i o = 𝟘 := by
  obtain ⟨k,h⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt ht)
  rw [h,TreeN.succ_add,after_zero]

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

theorem at_delay (j : Z) (i : Bool) (a t : TreeN) :
    out p c q n T j (port j i a) i (a+t) = D p g (state p q n t) i o := by
  rcases TreeN.le_or_lt t (tick n) with h|h
  · have e := shift_deliver hh j (stream p q n) a a h
    cases i
    · exact congrArg Prod.snd e
    · exact congrArg Prod.fst e
  · have e := shift_delivered_out hh j (stream p q n) a a h
    rw [past p q n h]
    cases i
    · exact congrArg Prod.snd e
    · exact congrArg Prod.fst e

theorem simultaneous (j : Z) (i : Bool) (a : TreeN) :
    matchesAt p c q n T j (port j i a) i a := by
  intro t
  rcases TreeN.le_or_lt a t with h|h
  · obtain ⟨k,hk⟩ := TreeN.exists_of_le h
    rw [hk,at_delay q n hh,TreeN.add_comm a]
    cases k with
    | nil =>
      change D p g (state p q n o) i o = PacketAge.sample p g (state p q n a) i a
      rw [initial_dark,← packet_sample]
      exact (quiet p q n a o i).symm
    | cons d k =>
      cases d
      exact (delayed_value p q n k i a).symm
  · have e := shift_early hh j (tick n) (stream p q n) h
    have hu : D p g (state p q n t) i a = 𝟘 := by
      obtain ⟨k,hk⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
      rw [hk,TreeN.add_comm,quiet]
    rw [← packet_sample,hu]
    cases i
    · exact e.2
    · exact e.1

def stations (T : H p → H p) (m d : TreeN) : Prop :=
  let j := -zN d
  let a := -zN (m+d)
  let b := zN (m+d)
  matchesAt p c q n T 𝟘 a false (m+d) ∧ matchesAt p c q n T 𝟘 b true (m+d) ∧
  matchesAt p c q n T j a false m ∧ matchesAt p c q n T j b true ((m+d)+d)

theorem switch (m d : TreeN) : stations (p := p) (c := c) q n T m d := by
  have x := simultaneous q n hh 𝟘 false (m+d)
  have y := simultaneous q n hh 𝟘 true (m+d)
  have l := simultaneous q n hh (-zN d) false m
  have r := simultaneous q n hh (-zN d) true ((m+d)+d)
  simp only [port,Bool.false_eq_true,ite_false,ite_true,zero_add] at x y l r
  rw [TreeZ.ofN_add,add_comm (zN (m+d)),← add_assoc,neg_add_cancel,zero_add] at r
  rw [add_comm (-zN d),← neg_add,← TreeZ.ofN_add] at l
  exact ⟨x,y,l,r⟩

omit hh in
theorem prototype (p : N) (c : Site) :
    ∃ T R : H p → H p, Native p c U U T R ∧
    ∀ q n m d, stations (p := p) (c := c) q n T m d := by
  obtain ⟨T,R,h,_⟩ := ballistic_exists p c
  exact ⟨T,R,h,fun q n => switch q n h⟩

end CNNA.PaperESpace
