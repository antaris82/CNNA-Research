module

public import LocalStar.NumberRealBridge
public import LocalStar.LinearSplitBridge
public import LocalStar.DualReflexivity

@[expose] public section

/-!
# Task 18 — control instances of the composite-transition bridges

Concrete instances (the alphabet `ChildOmega` of `QStar`, arity two and arity four) of the
universal statements of `NumberRealBridge`, `LinearSplitBridge` and `DualReflexivity`.  They support and do not replace the universal
theorems.
-/

open TreeN Word

namespace LocalStar.Task18Tests

open Info NumRealBridge

/-- The `QStar` alphabet: the real values of primitive triples over `TreeR QStar` have exactly the
fibers of the Foundation fraction relation. -/
theorem omega_real_fiber (t t' : TriplePath ChildOmega) :
    TreeR.ofQ (TreeQ.mk t) = TreeR.ofQ (TreeQ.mk t') ↔ TriplePath.Rel t t' :=
  realTriple_fiber t t'

/-- Arity four: two triples (`1/1` and `2/2`) with the same real value and different first
addresses. -/
theorem b4_real_collision :
    TreeR.ofQ (TreeQ.mk (NumRep.tOne (α := Child (succ (succ (succ (succ zero))))))) =
        TreeR.ofQ (TreeQ.mk NumRep.tTwo) ∧
      (NumRep.tOne (α := Child (succ (succ (succ (succ zero)))))).p1 ≠ NumRep.tTwo.p1 :=
  ⟨realTriple_collision.same, realTriple_collision.differ⟩

/-- Arity two: the two depth-one words have the same real length value and are distinct. -/
theorem b2_length_collision :
    TreeR.natR (K := QStar) (pathSum [Child.first (zero_lt_succ one)]) =
        TreeR.natR (pathSum [Child.second (lt_succ_self one)]) ∧
      ([Child.first (zero_lt_succ one)] : Word (Child two)) ≠ [Child.second (lt_succ_self one)] :=
  ⟨(realLength_fiber _ _).2 rfl,
    fun h => Child.first_ne_second _ _ (List.cons.inj h).1⟩

/-- Arity four over `QStar`: `split` is a bijection onto `L × T` (image characterization). -/
theorem b4_split_image (l s : ChildModule.F QStar (succ (succ (succ (succ zero))))) :
    (∃ x, LinInfo.split x = (l, s)) ↔ ChildModule.InL l ∧ ChildModule.InS s :=
  LinInfo.split_image (zero_lt_succ _) l s

/-- Arity two: a linear functional on the dual of the star carrier is evaluation at `evalVec`,
e.g. the functional `φ ↦ φ e_center` is evaluation at the center unit vector. -/
theorem b2_reflexive (φ : (LV two → QStar) → QStar) (hφ : IsLin φ) :
    (fun ψ : (LV two → QStar) → QStar => ψ (dV LV.center)) φ =
      φ (evalVec (fun ψ : (LV two → QStar) → QStar => ψ (dV LV.center))) :=
  double_dual_repr (isLin2_eval _) hφ

end LocalStar.Task18Tests
end
