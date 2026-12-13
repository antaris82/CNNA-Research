module

public import LocalStar.PrefixSpanBridge

@[expose] public section

/-!
# Task 26 — kernel-checked controls for the scalar-free prefix carrier and its representation

Concrete instances at arities zero, one, two and four.  They are regression evidence and do not
replace the universal theorems of `ScalarFreePrefix` and `PrefixSpanBridge`.
-/

open ListOps

namespace LocalStar.Task26Tests

open GlobalOp GEnd PrefixPartial

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

theorem d01 : d0 ≠ d1 := fun e => nomatch congrArg Child.idx e
theorem h01 : h0 ≠ h1 := fun e => nomatch congrArg Child.idx e

/-! ## Arity zero -/

theorem test_b0_carrier (p : PrefixPartial TreeN.zero) : p = PrefixPartial.zero ∨ p = one :=
  arity_zero_carrier p

theorem test_b0_one_one : mulP (one : PrefixPartial TreeN.zero) one = one := rfl

theorem test_b0_comm (p q : PrefixPartial TreeN.zero) : mulP p q = mulP q p := arity_zero_comm p q

theorem test_b0_no_max (e : PrefixPartial TreeN.zero) : ¬ MaxProperIdem e := arity_zero_no_max e

theorem test_b0_defect : Eqv (sub (rho one) (levelSum (b := TreeN.zero))) id := rootDefect_arity_zero

/-! ## Arity one -/

theorem test_b1_back_fwd : mulP (PrefixPartial.pair [] [u1]) (PrefixPartial.pair [u1] []) = one := rfl

theorem test_b1_fwd_back : mulP (PrefixPartial.pair [u1] []) (PrefixPartial.pair [] [u1]) = PrefixPartial.pair [u1] [u1] := rfl

theorem test_b1_noncomm : mulP (PrefixPartial.pair [] [u1]) (PrefixPartial.pair [u1] []) ≠ mulP (PrefixPartial.pair [u1] []) (PrefixPartial.pair [] [u1]) :=
  fun h => nomatch h

theorem test_b1_deep : mulP (PrefixPartial.pair [] [u1, u1]) (PrefixPartial.pair [u1] []) = PrefixPartial.pair [] [u1] := rfl

theorem test_b1_no_zero_div : mulP (PrefixPartial.pair [] [u1, u1]) (PrefixPartial.pair [u1, u1, u1] [u1]) ≠ PrefixPartial.zero :=
  unary_mul_ne_zero (pair_ne_zero _ _) (pair_ne_zero _ _)

theorem test_b1_fwd_comm : mulP (PrefixPartial.pair [u1] []) (PrefixPartial.pair [u1, u1] []) = mulP (PrefixPartial.pair [u1, u1] []) (PrefixPartial.pair [u1] []) :=
  unary_fwd_comm _ _

theorem test_b1_history (l : Word (GenSym TreeN.one)) : evalSym l ≠ PrefixPartial.zero :=
  unary_evalSym_ne_zero l

theorem test_b1_history_loss :
    evalSym [GenSym.bwd u1, GenSym.fwd u1] = evalSym ([] : Word (GenSym TreeN.one)) :=
  (evalSym_not_injective u1).1

/-! ## Arity two -/

theorem test_b2_incomp : mulP (PrefixPartial.pair [] [d0]) (PrefixPartial.pair [d1] []) = PrefixPartial.zero := rfl

theorem test_b2_incomp_general : mulP (PrefixPartial.pair [] [d0]) (PrefixPartial.pair [d1] []) = PrefixPartial.zero :=
  (distinct_children_zero_product d01).1

theorem test_b2_orth : mulP (PrefixPartial.pair [d0] [d0]) (PrefixPartial.pair [d1] [d1]) = PrefixPartial.zero :=
  maxProperIdem_orth d01

theorem test_b2_defect_ne_zero : ¬ Eqv (sub (rho one) (levelSum (b := TreeN.two))) GEnd.zero :=
  rootDefect_ne_zero

theorem test_b2_levelSum_ne_id : ¬ Eqv (levelSum (b := TreeN.two)) (rho one) := levelSum_ne_id

theorem test_b2_proper : ¬ InPrefixSpan (collapse : GEnd TreeN.two) := span_proper d0

/-! ## Arity four -/

theorem test_b4_caseA : mulP (PrefixPartial.pair [h1] [h0]) (PrefixPartial.pair [h0, h1] [h1]) = PrefixPartial.pair [h1, h1] [h1] := rfl

theorem test_b4_caseB : mulP (PrefixPartial.pair [h1] [h0, h1]) (PrefixPartial.pair [h0] []) = PrefixPartial.pair [h1] [h1] := rfl

theorem test_b4_caseC : mulP (PrefixPartial.pair [h1] [h0, h1]) (PrefixPartial.pair [h1, h1] [h0]) = PrefixPartial.zero := rfl

theorem test_b4_inverse :
    invP (mulP (PrefixPartial.pair [h1] [h0]) (PrefixPartial.pair [h0, h1] [h1])) = mulP (invP (PrefixPartial.pair [h0, h1] [h1])) (invP (PrefixPartial.pair [h1] [h0])) :=
  invP_mulP _ _

theorem test_b4_max : MaxProperIdem (PrefixPartial.pair [h0] [h0] : PrefixPartial four) :=
  (maxProperIdem_iff _).mpr ⟨h0, rfl⟩

theorem test_b4_not_max : ¬ MaxProperIdem (PrefixPartial.pair [h1, h0] [h1, h0] : PrefixPartial four) := fun h => by
  obtain ⟨c, hc⟩ := (maxProperIdem_iff _).mp h
  have e := (pair_inj hc).1
  injection e with _ e2
  exact nomatch e2

theorem test_b4_faithful : ¬ Eqv (rho (PrefixPartial.pair [h0] [] : PrefixPartial four)) (rho (PrefixPartial.pair [] [h0])) := fun h =>
  nomatch rho_faithful h

theorem test_b4_point :
    Energy.FinPot.Eqv ((rho (PrefixPartial.pair [h1] [h0] : PrefixPartial four)).app (pointPot [h0, h1])) (pointPot [h1, h1]) :=
  rho_pair_point_appL [h1] [h0] [h1]

theorem test_b4_mul_rep :
    Eqv (rho (mulP (PrefixPartial.pair [h1] [h0]) (PrefixPartial.pair [h0, h1] [h1]) : PrefixPartial four))
      (comp (rho (PrefixPartial.pair [h1] [h0])) (rho (PrefixPartial.pair [h0, h1] [h1]))) := rho_mul _ _

theorem test_b4_matUnit : InPrefixSpan (matUnit [h0] [h1, h0] : GEnd four) := matUnit_in_span _ _

theorem test_b4_lap : InPrefixSpan (lapOp : GEnd four) := lapOp_in_span

theorem test_b4_levelSum_ne_id : ¬ Eqv (levelSum (b := four)) (rho one) := levelSum_ne_id

theorem test_b4_primGen_shift : InPrefixSpan (shiftGen h1 : GEnd four) :=
  (primGen_iff_span _).mp (PrimGen.shift h1)

end LocalStar.Task26Tests
end
