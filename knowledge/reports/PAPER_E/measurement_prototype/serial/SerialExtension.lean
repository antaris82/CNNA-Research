import Phase3_0183.GenesisDRPSerialCounter
import LagFrame

/-!
The rational A-priority serial rule, extended to the same decidable quadratic
coordinates as the prototype. `false` designates A and `true` B. The normalized
input has unit price and ignores early and late contacts. `first_irrational`
locates the obstruction to using the rational step directly.

Agreement is along the ideal port orbit for the supplied empty initialization.
It follows by induction from the post-silent independent-exclusivity theorem.
No all-input identification or second derivation of the detector law follows.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge CNNA.PaperELimit CNNA.PaperEPrototype CNNA.PaperFOutletLimit
namespace CNNA.PaperESerial

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Q" => QStar
local notation "E" => Quad × Quad

def step (r x : E) : (E) × Option Bool :=
  let a := countStep r.1 x.1
  let b := countStep r.2 x.2
  if a.1 = u then ((a.2,qadd r.2 x.2), some false)
  else if b.1 = u then ((a.2,b.2),some true)
  else ((a.2,b.2),none)

def liftPair (v : Q × Q) : E := (qconst v.1,qconst v.2)

private theorem qsum (a b : Q) : qadd (qconst a) (qconst b) = qconst (a+b) := by
  change (a+b,(𝟘 : Q)+𝟘) = (a+b,𝟘)
  rw [zero_add]

theorem count_rat (a b : Q) :
    countStep (qconst a) (qconst b) =
      if 𝟙 ≤ a+b then (u,qconst (a+b + -𝟙)) else (o,qconst (a+b)) := by
  have hh : 𝟙 ≤ eval (qadd (qconst a) (qconst b)) ↔ 𝟙 ≤ a+b := by
    rw [qsum,eval_const,← ofQ_one]
    exact ⟨le_of_ofQ_le,ofQ_le_ofQ⟩
  letI := decideGEOne (qadd (qconst a) (qconst b))
  unfold countStep
  by_cases h : 𝟙 ≤ a+b
  · rw [ite_eq_left (hh.mpr h),ite_eq_left h,qsum,qsum]
  · rw [ite_eq_right (fun k => h (hh.mp k)),ite_eq_right h,qsum]

theorem conservative (r x : Q × Q) :
    step (liftPair r) (liftPair x) =
      (liftPair (ffDRPSerialStep r x).1,(ffDRPSerialStep r x).2) := by
  dsimp only [step,liftPair,ffDRPSerialStep]
  rw [count_rat,count_rat,qsum]
  by_cases ha : 𝟙 ≤ r.1+x.1
  · rw [ite_eq_left ha,ite_eq_left ha]
    rfl
  · rw [ite_eq_right ha,ite_eq_right ha]
    by_cases hb : 𝟙 ≤ r.2+x.2
    · rw [ite_eq_left hb,ite_eq_left hb]
      rfl
    · rw [ite_eq_right hb,ite_eq_right hb]
      rfl

theorem first_irrational (q : Q) : eval (weight u) ≠ ofQ q := by
  intro h
  have a : eval (qadd (weight u) (qconst (-q))) = 𝟘 := by
    rw [eval_add,eval_const,ofQ_neg,h,add_neg_cancel]
  have z := (eval_injective_zero _ _ a).2
  change (phaseOrbit u).1*(phaseOrbit u).2 + (𝟘 : Q) = 𝟘 at z
  change (phaseC*𝟙 + -(quarterQ*r162SevenQ*𝟘))*(quarterQ*𝟙+phaseC*𝟘)+𝟘=𝟘 at z
  rw [mul_one,mul_zero,neg_zero,add_zero,mul_one,mul_zero,add_zero,add_zero,phaseC,neg_mul] at z
  have p := TOField.mul_pos threeQuarter_pos quarter_pos
  have t := TOField.add_lt_add_right (-(threeQuarterQ*quarterQ)) p
  rw [zero_add,add_neg_cancel,z] at t
  exact TOField.lt_irrefl _ t

def input (n : TreeN) : E := (weight n,counterWeight n)

def independent (n : TreeN) : E := ((run 𝟘 weight n).2,(run 𝟘 counterWeight n).2)

def bank : TreeN → E
  | [] => (qconst 𝟘,qconst 𝟘)
  | _::n => (step (bank n) (input n)).1

def signal (n : TreeN) := (step (bank n) (input n)).2

private theorem skipped {r x : Quad} (h : (countStep r x).1=o) :
    (countStep r x).2 = qadd r x := by
  letI := decideGEOne (qadd r x)
  dsimp only [countStep] at h ⊢
  split at h
  · cases h
  · rename_i h'
    rw [ite_eq_right h']

theorem silent : step (bank o) (input o) = (independent u,none) := by
  have a : (countStep (qconst 𝟘) (weight o)).1 = o := (congrArg Prod.fst zero_first.1)
  have b : (countStep (qconst 𝟘) (counterWeight o)).1 = o := (congrArg Prod.fst zero_first.2)
  change step (qconst 𝟘,qconst 𝟘) (weight o,counterWeight o) = _
  dsimp only [step]
  rw [a,b]
  rfl

theorem coupled (n : TreeN) :
    step (independent (s n)) (input (s n)) =
      (independent (s (s n)), if pulse weight n = u then some false else some true) := by
  dsimp only [step,independent,input]
  rcases pulse_pair apparatus.out n with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [ite_eq_left hl]
    unfold CNNA.PaperETemporal.pulse at hl hr
    rw [hl,← skipped hr]
    rfl
  · unfold CNNA.PaperETemporal.pulse at hl hr
    unfold CNNA.PaperETemporal.pulse
    rw [hl,hr]
    rfl

theorem bank_identity (n : TreeN) : bank n = independent n := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    cases a
    cases n with
    | nil => exact congrArg Prod.fst silent
    | cons b n =>
      cases b
      change (step (bank (s n)) (input (s n))).1 = _
      change bank (s n) = independent (s n) at ih
      rw [ih,coupled]
      rfl

theorem signal_iff (n : TreeN) :
    (signal (s n)=some false ↔ pulse weight n=u) ∧
    (signal (s n)=some true ↔ pulse counterWeight n=u) := by
  have no : o ≠ u := fun h => nomatch h
  rw [signal,bank_identity,coupled]
  rcases pulse_pair apparatus.out n with ⟨hl,hr⟩|⟨hl,hr⟩
  · simp only [hl,hr,ite_true,Option.some.injEq,Bool.false_eq_true,no,and_true]
  · simp only [hl,hr,no,ite_false,Option.some.injEq,Bool.true_eq_false,and_true]

open CNNA.PaperELag

def serialMark (l k : TreeN) : Bool :=
  decide (signal (s (k+l)) = some false ∧ signal (s k) = some true)

theorem mark_identity (l : TreeN) : serialMark l = mark l := by
  funext k
  unfold serialMark mark
  simp only [(signal_iff (k+l)).1,(signal_iff k).2]

theorem recorded (p : OmegaNode o) (Λ : Frames) (a : Ages) :
    (∀ l k, serialMark l k = true ↔ pairAt p ideal Λ a l k) ∧
    TreeR.ConvergesTo (measured (serialMark o)) 𝟘 ∧
    TreeR.ConvergesTo (measured (serialMark u)) C1 ∧
    TreeR.ConvergesTo (measured (serialMark TreeN.two)) C2 := by
  rw [show serialMark = mark from funext mark_identity]
  exact recorded_in_every_frame p Λ a

end CNNA.PaperESerial
