module

public import LocalStar.UnaryPresentedComparison
public import LocalStar.PresentedPrefixTests

@[expose] public section

/-!
# Task 29 — kernel-checked controls for the generic presentation

Concrete instances: empty alphabet (`Child zero`), singleton (`UnitChild`, `Child one`), two and
four letters (`Child two`, `Child four`) and an infinite alphabet (`TreeN`, the countable arity
`ChildOmega`).  The `decide` tests run the constructive normalizer `normalizeOn` inside the
kernel.  The strengthened regression tests replace the weak Task 28 controls without removing them:
`test_b4_arity` (which proves `four = four`) is complemented by `test_arity_four_two` (no
isomorphism between the presented algebras of arities four and two), and `test_b2_distance` (a
mere instantiation of a general equivalence) by `test_b2_distance_value` / `test_b2_distance_not_one` /
`test_b4_resistance_values`, which compute actual distances and resistances.
-/

open ListOps CSR CRing TField TOField

namespace LocalStar.Task29Tests

open PresentedOn RawTermOn PresentedPrefixTests UnaryUniversal UnaryPresented GenericComparison

/-! ## Empty alphabet -/

theorem test_empty_two_elements :
    (∀ x : PresentedOn (Child TreeN.zero), x = zeroOn ∨ x = oneOn) ∧
    (zeroOn : PresentedOn (Child TreeN.zero)) ≠ oneOn :=
  empty_alphabet_two_elements Child.zero_empty

/-! ## Singleton alphabets -/

theorem test_unit_fd_iso : ∀ x : FDOn UnitChild, treeNToFD (fdToTreeN x) = x := fd_unary_iso.2.1

theorem test_unit_gen_length : fdToTreeN genFD = TreeN.one := fd_unary_iso.1 TreeN.one

theorem test_unit_three : fdToTreeN (mulFDOn genFD (mulFDOn genFD genFD)) = three := by
  rw [fdToTreeN_mul, fdToTreeN_mul, test_unit_gen_length]
  rfl

theorem test_unit_comm (x y : FDOn UnitChild) : mulFDOn x y = mulFDOn y x := fd_unary_comm x y

theorem test_unit_length_compat (x : FDOn UnitChild) :
    PresentedPrefix.lenQ (unaryToFDQ x) = fdToTreeN x :=
  unary_length_compat.1 x

theorem test_b1_decide_not_one :
    ¬ PresentedRelOn (mul (fwd u1) (bwd u1)) (one : RawTermOn (Child TreeN.one)) := by decide

/-! ## Two letters -/

theorem test_b2_decide_zero : PresentedRelOn (mul (bwd d0) (fwd d1)) (zero : RawTermOn (Child TreeN.two)) := by
  decide

theorem test_b2_decide_prefix :
    PresentedRelOn (mul (nfTermOn [d0] [d1, d0]) (nfTermOn [d1, d0] [])) (nfTermOn [d0] []) := by decide

theorem test_b2_noncomm :
    mulOn (fwdOn d0) (fwdOn d1) ≠ mulOn (fwdOn d1) (fwdOn d0) ∧
    mulOn (bwdOn d0) (fwdOn d1) ≠ mulOn (fwdOn d1) (bwdOn d0) :=
  two_generators_noncomm d01

theorem test_b2_zero_divisors :
    mulOn (bwdOn d0) (fwdOn d1) = zeroOn ∧ bwdOn d0 ≠ zeroOn ∧ fwdOn d1 ≠ zeroOn :=
  two_generators_zero_product d01

theorem test_b2_irred : IsIrredOn (fwdOn d1) :=
  (irred_iff (decProp (Child TreeN.two)) _).mpr ⟨d1, rfl⟩

theorem test_b2_not_irred : ¬ IsIrredOn (fwdWordQ [d0, d1]) := fun h => by
  obtain ⟨c, hc⟩ := (irred_iff (decProp (Child TreeN.two)) _).mp h
  rw [← fwdWordQ_single] at hc
  exact nomatch fwdWordQ_injective hc

theorem test_b2_parent :
    ParentOn (fwdWordQ [d0]) (fwdWordQ [d1, d0]) :=
  (parent_iff (decProp (Child TreeN.two)) _ _).mpr ⟨d1, rfl⟩

theorem test_b2_comparison : genToPres (nfOn [d0] [d1]) = PresentedPrefix.nfQ [d0] [d1] :=
  genToPres_nfOn _ _

theorem test_b2_history : ¬ (∀ t u : RawTermOn (Child TreeN.two), mk t = mk u → t = u) :=
  mk_not_injective d0

/-- The swap of the two letters of `Child two`. -/
def swap2 (c : Child TreeN.two) : Child TreeN.two := if c = d0 then d1 else d0

theorem swap2_swap2 (c : Child TreeN.two) : swap2 (swap2 c) = c := by
  rcases Child.two_cases c with h | h
  · have e : c = d0 := h
    rw [e]; decide
  · have e : c = d1 := h
    rw [e]; decide

def swapEquiv : AlphaEquiv (Child TreeN.two) (Child TreeN.two) :=
  ⟨swap2, swap2, swap2_swap2, swap2_swap2⟩

/-- A nontrivial automorphism and its recovered generator permutation. -/
theorem test_b2_automorphism :
    genMap (isoOfEquiv swapEquiv) d0 = d1 ∧ (isoOfEquiv swapEquiv).toFun (bwdOn d1) = bwdOn d0 :=
  ⟨genMap_isoOfEquiv swapEquiv d0, rfl⟩

/-! ## Concrete distances and resistances (strengthening `test_b2_distance`) -/

theorem natCast_two_eq' : natCast (K := QStar) TreeN.two = 𝟙 + 𝟙 := by
  rw [show natCast (K := QStar) TreeN.two = 𝟙 + natCast TreeN.one from rfl, natCast_one]

/-- The siblings `[d0]` and `[d1]` are at resistance `2` and at algebraic distance `two`. -/
theorem test_b2_distance_value :
    FTree.globalR [d0] [d1] = 𝟙 + 𝟙 ∧
    RootedRel.RDist PresentedPrefix.ParentQS (PresentedPrefix.wordQ [d0]) (PresentedPrefix.wordQ [d1])
      TreeN.two :=
  ⟨FTree.globalR_siblings [] d01, (PresentedPrefix.rdistQ_globalR _ _ _).mpr
    (by rw [natCast_two_eq']; exact (FTree.globalR_siblings [] d01).symm)⟩

/-- The distance between the siblings is **not** `one`. -/
theorem test_b2_distance_not_one :
    ¬ RootedRel.RDist PresentedPrefix.ParentQS (PresentedPrefix.wordQ [d0]) (PresentedPrefix.wordQ [d1])
      TreeN.one := fun h => by
  obtain ⟨n, _, hu⟩ := PresentedPrefix.rdistQ_exists_unique (PresentedPrefix.wordQ [d0])
    (PresentedPrefix.wordQ [d1])
  have e1 := hu _ h
  have e2 := hu _ test_b2_distance_value.2
  rw [← e2] at e1
  exact nomatch e1

/-- Concrete resistances at arity four: siblings at depth two, and root to depth two. -/
theorem test_b4_resistance_values :
    FTree.globalR [h1, h0] [h3, h0] = 𝟙 + 𝟙 ∧ FTree.globalR [] [h1, h0] = 𝟙 + 𝟙 := by
  refine ⟨FTree.globalR_siblings [h0] (fun e => nomatch congrArg Child.idx e), ?_⟩
  have h := PresentedPrefix.lenQ_globalR (PresentedPrefix.wordQ [h1, h0])
  rw [PresentedPrefix.qWord_wordQ] at h
  rw [← h]
  exact natCast_two_eq'

/-! ## Four letters and genuinely different arities (strengthening `test_b4_arity`) -/

theorem test_b4_decide_long :
    PresentedRelOn (mul (mul (bwd h3) (fwd h3)) (mul (fwdWordOn [h1, h0]) (bwdWordOn [h1, h0])))
      (mul (fwd h1) (mul (fwd h0) (mul (bwd h0) (bwd h1)))) := by decide

theorem test_b4_decide_not : ¬ PresentedRelOn (mul (bwd h0) (fwd h0)) (mul (fwd h0) (bwd h0)) := by decide

/-- **No isomorphism** between the presented algebras of arities four and two (Task 28 form). -/
theorem test_arity_four_two (ψ : PresentedPrefix.PresAlgIso four TreeN.two) : False :=
  nomatch PresentedPrefix.presented_arity_invariant ψ

/-- **No isomorphism** between the generic presented algebras over `Child four` and `Child two`. -/
theorem test_generic_arity_four_two (f : AlgIsoOn (Child four) (Child TreeN.two)) : False :=
  nomatch generic_arity_invariant f

/-! ## Infinite alphabet (`TreeN`, countably many generators) -/

theorem test_omega_decide :
    PresentedRelOn (mul (bwd TreeN.two) (mul (fwd TreeN.two) (fwd three)))
      (fwd three : RawTermOn TreeN) := by decide

theorem test_omega_zero : PresentedRelOn (mul (bwd TreeN.zero) (fwd four)) (zero : RawTermOn TreeN) := by
  decide

theorem test_omega_irred (n : TreeN) : IsIrredOn (fwdOn n) := (irred_iff (decProp TreeN) _).mpr ⟨n, rfl⟩

/-! ## Unary universal property and group completion -/

theorem test_treeNLift_value : treeNLift treeNMonoid TreeN.two three = TreeN.succ (TreeN.succ four) := rfl

theorem test_treeNLift_identity (n : TreeN) : treeNLift treeNMonoid TreeN.one n = n := treeNLift_self n

end LocalStar.Task29Tests

end
