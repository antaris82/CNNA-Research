module

public import LocalStar.GlobalAlgebraReconstruction

@[expose] public section

/-!
# Task 25 — kernel-checked controls for the forward/backward word operations

Concrete instances at arities zero, one, two and four (root and nonroot addresses, the identity,
single and multiple coordinates).  They are regression evidence and do not replace the universal
theorems of `GlobalPrefixOperators`, `PrimitiveGeneratedOperators` and
`GlobalAlgebraReconstruction`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task25Tests

open Energy FTree GlobalOp GEnd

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

theorem test_b0_rootProj : Eqv (rootProj : GEnd TreeN.zero) id := rootProj_arity_zero

theorem test_b0_lap : Eqv (lapOp : GEnd TreeN.zero) zero := lapOp_arity_zero

theorem test_b0_lap_formula : Eqv (lapGen : GEnd TreeN.zero) lapOp := lapOp_generated

theorem test_b0_center (A : GEnd TreeN.zero) : Central A := (center_iff A).mpr ⟨_, arity_zero_scalar A⟩

theorem test_b0_all_generated (A : GEnd TreeN.zero) : PrimGen A := primGen_arity_zero A

/-! ## Arity one -/

theorem test_b1_proper : ¬ PrimGen (collapse : GEnd TreeN.one) := collapse_not_primGen u1

theorem test_b1_back_shift : Eqv (comp (backGen u1) (shiftGen u1)) id := back_shift_gen_self u1

theorem test_b1_prefProj : Eqv (prefProj [u1]) (sub id rootProj) := arity_one_prefProj u1

theorem test_b1_noncomm : ¬ Eqv (comp (backGen u1) (shiftGen u1)) (comp (shiftGen u1) (backGen u1)) :=
  back_shift_noncomm u1

theorem test_b1_root_ne_zero : ¬ Eqv (rootProj : GEnd TreeN.one) zero := rootProj_ne_zero

theorem test_b1_lap_root : ent (lapOp : GEnd TreeN.one) [] [] = natCast TreeN.one := lap_diag_root

theorem test_b1_lap_nonroot : ent (lapOp : GEnd TreeN.one) [u1, u1] [u1, u1] = natCast TreeN.two :=
  lap_diag_cons u1 [u1]

theorem test_b1_not_canonical : ¬ Eqv (adU u1 rootProj) rootProj := adU_rootProj_ne u1

/-! ## Arity two -/

theorem test_b2_back_shift_ne : Eqv (comp (backGen d0) (shiftGen d1)) zero := back_shift_gen_ne d01

theorem test_b2_orth : Eqv (comp (prefProj [d0]) (prefProj [d1])) zero := prefProj_gen_orth d01

theorem test_b2_back_compose : Eqv (backWord [d0, d1]) (comp (backWord [d1]) (backWord [d0])) :=
  backWord_appL [d0] [d1]

theorem test_b2_back_point : FinPot.Eqv ((backWord [d0, d1]).app (pointPot [d0, d1, d0])) (pointPot [d0]) :=
  backWord_point_appL [d0, d1] [d0]

theorem test_b2_back_point_zero : FinPot.Eqv ((backGen d0).app (pointPot [d1, d0])) FinPot.zero :=
  backGen_point_ne d01 [d0]

theorem test_b2_unit_mul : Eqv (comp (matUnit [d0] [d1, d1]) (matUnit [d1, d1] [])) (matUnit [d0] []) :=
  matUnit_mul_eq [d0] [d1, d1] []

theorem test_b2_unit_mul_zero : Eqv (comp (matUnit [d0] [d1]) (matUnit [d0] [])) zero :=
  matUnit_mul_ne [d0] [] (fun e => d01 (List.cons.inj e).1.symm)

theorem test_b2_lap : Eqv (lapGen : GEnd TreeN.two) lapOp := lapOp_generated

theorem test_b2_polycyclic : Eqv (comp (pwb [d0] [d1]) (pwb [d1, d0] [])) (pwb [d0, d0] []) :=
  pwb_mul_ext [d0] [d1] [d0] []

/-! ## Arity four -/

theorem nodup_S4 : NodupL ([[], [h0], [h1, h0]] : List (Word (Child four))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => h.elim, trivial⟩
  · cases h with
    | inl e => exact nomatch e
    | inr h =>
      cases h with
      | inl e => exact nomatch e
      | inr h => exact h.elim
  · cases h with
    | inl e => exact h01 (List.cons.inj e).1
    | inr h => exact h.elim

/-- A three-coordinate operator (root, child, grandchild) at arity four is generated. -/
theorem test_b4_matExt (M : Word (Child four) → Word (Child four) → QStar) :
    PrimGen (matExt [[], [h0], [h1, h0]] M) :=
  primGen_matExt nodup_S4 M

theorem test_b4_proper : ∃ A : GEnd four, ¬ PrimGen A := primGen_proper h0

theorem test_b4_lap : PrimGen (lapOp : GEnd four) := primGen_lapOp

theorem test_b4_lap_root : ent (lapOp : GEnd four) [] [] = natCast four := lap_diag_root

theorem test_b4_lap_nonroot : ent (lapOp : GEnd four) [h1, h0] [h1, h0] = natCast (TreeN.succ four) :=
  lap_diag_cons h1 [h0]

theorem test_b4_transport : Eqv (adU h0 rootProj) (projS [[h0]]) := adU_rootProj h0

theorem test_b4_shift_not_preserved : ¬ ∃ u : Word (Child four), Eqv (adU h0 (shiftGen h0)) (shiftWord u) :=
  adU_shift_not_shift h0

theorem test_b4_lap_moved : ¬ Eqv (adU h0 lapOp) lapOp := adU_lap_ne h0

theorem test_b4_center (A : GEnd four) (h : Central A) : Eqv A (scalar (ent A [] [])) :=
  scalar_of_comm_matUnits A fun _ => h _

end LocalStar.Task25Tests
end
