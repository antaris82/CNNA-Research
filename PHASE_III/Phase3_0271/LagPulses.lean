import Phase3_0271.LagCuts
import Phase3_0270.Latency

/-!
Decode the *actual* native binary counts.  No auxiliary phase or choice of
integer parts occurs in this file.  The values follow by uniqueness of the paid
integer in the input balance, including the initially silent block.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.IntrinsicCounter
open CNNA.PaperECalibration CNNA.PaperECalibration.SeedBounds

namespace CNNA.PaperELagCoding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)
local notation "Spec" => ffDRPExactRealDrainSpec
local notation "A" => (fun k => num (pulse weight k))
local notation "B" => (fun k => num (pulse counterWeight k))

def bit (a : Bool) : F := if a then 𝟙 else 𝟘

def event (lag k : TreeN) : F := num (pulse counterWeight k) * num (pulse weight (k+lag))

theorem bit_zero : bit false = 𝟘 := rfl
theorem bit_one : bit true = 𝟙 := rfl

theorem pulse_sum (i : TreeN) : A i+B i=𝟙 := by
  change num (pulse weight i) + num (pulse counterWeight i) = 𝟙
  rcases pulse_pair apparatus.out i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,TreeR.natR_one,show num o = 𝟘 from rfl,add_zero]
  · rw [a,b,TreeR.natR_one,show num o = 𝟘 from rfl,zero_add]

private theorem next (i : TreeN) :
    num (pick false (s i)) + A i = num (pick false (s (s i))) := by
  rw [← TreeR.natR_add,pick_run,pick_run]
  rfl

private theorem pay (i : TreeN) :
    Spec (halfMeasure i+shift i) (pick false i) (eval (carry false i)) := by
  have he := IntrinsicCounter.calibrated false i
  rw [← ideal_history,endpoints,ideal_unit,mul_one] at he
  exact he

private theorem same_bin {n m : TreeN} {r y : F} (hs : Spec (num n+y) m r)
    (hy : 𝟘 ≤ y) (hu : y < 𝟙) : num m = num n :=
  congrArg num (exact_bin_unique hs (show Spec (num n+y) n y from ⟨rfl,hy,hu⟩)).1

private theorem prev_bin {n m : TreeN} {r y : F} (hs : Spec (num n+y) m r)
    (hy : -𝟙 < y) (hu : y < 𝟘) : num m+𝟙 = num n := by
  have hl := TreeR.add_lt_add_right 𝟙 hy
  rw [neg_add_cancel] at hl
  have hh := TreeR.add_lt_add_right 𝟙 hu
  rw [zero_add] at hh
  have hp : Spec (num n+(y+𝟙)) (m+u) r := by
    refine ⟨?_,hs.2⟩
    rw [TreeR.natR_add,TreeR.natR_one,add_right_comm,hs.1,add_assoc]
  have he := same_bin hp (TreeR.le_of_lt hl) hh
  rwa [TreeR.natR_add,TreeR.natR_one] at he

private theorem twice (n : TreeN) : halfMeasure (n+n) = num n := by
  rw [halfMeasure,TreeR.natR_add,mul_comm,half_cancel]

private theorem small : H < (𝟙:F) := by
  have he := TreeR.add_lt_add_right H c109_half_pos
  rwa [zero_add,c109_half_double] at he

theorem odd_balance (n : TreeN) :
    num (pick false (s (n+n))) + bit (dip (n+n)) = num n := by
  have he := pay (s (n+n))
  rw [half_next,twice,add_assoc] at he
  have hr := deviation_range (n+n)
  have hc : H + shift (s (n+n)) < 𝟘 ↔ shift (s (n+n)) < -H := by
    rw [add_comm H,← neg_neg H,sublt,zero_add,neg_neg]
  cases hd : dip (n+n) with
  | false =>
    have hl := TreeR.le_of_not_lt (fun h => Bool.eq_false_iff.mp hd
      ((dip_shift _).mpr (hc.mp h)))
    have hh := TreeR.add_lt_add_right H hr.2
    rw [add_comm (shift _),c109_half_double] at hh
    rw [bit_zero,add_zero]
    exact same_bin he hl hh
  | true =>
    have hl := pluslt c109_half_pos (TreeR.le_of_lt hr.1)
    rw [zero_add] at hl
    exact prev_bin he hl (hc.mpr ((dip_shift _).mp hd))

private theorem strict_shift (i : TreeN) (hi : cut (s i) = false) : shift (s (s i)) < 𝟘 := by
  have h := TreeR.le_of_not_lt (fun h => Bool.eq_false_iff.mp hi ((cut_shift _).mpr h))
  have he : shift (s (s i)) = eval (𝟘,(weightPrefix weight (s (s i))).2) := by
    rw [shift_prefix,prefix_second]
    change _ = ofQ (𝟘:QStar)+_
    rw [ofQ_zero,zero_add]
  have hn : eval (𝟘,(weightPrefix weight (s (s i))).2) ≠ 𝟘 := fun he' =>
    prefix_second_ne apparatus.out i (eval_injective_zero _ _ he').2
  rw [he] at h ⊢
  rcases eval_apart_zero _ hn with ha|ha
  · exact ha
  · exact False.elim (TreeR.not_lt_of_le h ha)

theorem even_balance (n : TreeN) :
    num (pick false (s (s (n+n)))) = num n + bit (cut (s (n+n))) := by
  have he := pay (s (s (n+n)))
  rw [half_next,half_next,twice,add_assoc (num n),c109_half_double,← TreeR.natR_one,
    ← TreeR.natR_add] at he
  have hr := deviation_range (s (n+n))
  cases hd : cut (s (n+n)) with
  | false =>
    have hh := prev_bin he hr.1 (strict_shift _ hd)
    rw [TreeR.natR_add,TreeR.natR_one] at hh
    rw [bit_zero,add_zero]
    exact add_right_cancel hh
  | true =>
    have hh := same_bin he (TreeR.le_of_lt ((cut_shift _).mp hd)) (TreeR.lt_trans hr.2 small)
    rwa [TreeR.natR_add,TreeR.natR_one] at hh

theorem even_pulse (n : TreeN) :
    A (n+n) = bit (dip (n+n))+bit (cut (s (n+n))) := by
  have he := next (n+n)
  rw [even_balance,← odd_balance n,add_assoc] at he
  exact add_left_cancel he

theorem odd_pulse (n : TreeN) :
    B (s (n+n)) = bit (cut (s (n+n)))+bit (dip (s (s (n+n)))) := by
  have hh := odd_balance (s n)
  rw [TreeN.succ_add,TreeN.add_succ,← TreeN.add_one n,TreeR.natR_add,TreeR.natR_one] at hh
  have he := next (s (n+n))
  rw [← he,even_balance,add_assoc,add_assoc] at hh
  have hx := (add_left_cancel hh).trans (pulse_sum (s (n+n))).symm
  rw [add_left_comm] at hx
  exact (add_left_cancel hx).symm

end CNNA.PaperELagCoding
