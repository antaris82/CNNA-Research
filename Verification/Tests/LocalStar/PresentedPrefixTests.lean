module

public import LocalStar.PresentedPrefixDistance
public import LocalStar.PresentedPrefixHistory

@[expose] public section

/-!
# Task 28 — kernel-checked controls for the presented algebra

Concrete instances at arities zero, one, two and four.  The `decide` tests run the constructive
decision procedure `decPresentedRel` (structural evaluation, primitive child equality, prefix
comparison) inside the kernel.  They are regression evidence and do not replace the universal
theorems.
-/

open ListOps CSR CRing TField TOField

namespace LocalStar.PresentedPrefixTests

open PresentedPrefix RawPrefixTerm RootedRel FTree

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩
def h3 : Child four := ⟨three, by decide⟩

theorem d01 : d0 ≠ d1 := fun e => nomatch congrArg Child.idx e
theorem h01 : h0 ≠ h1 := fun e => nomatch congrArg Child.idx e

/-! ## Arity zero -/

theorem test_b0_two_elements : (∀ x : PresentedPrefix TreeN.zero, x = zeroQ ∨ x = oneQ) ∧
    (oneQ : PresentedPrefix TreeN.zero) ≠ zeroQ := arity_zero_two_elements

theorem test_b0_bracketing :
    mk (mul (mul one one) one) = (mk (mul one (mul one one)) : PresentedPrefix TreeN.zero) ∧
    mul (mul one one) one ≠ (mul one (mul one one) : RawPrefixTerm TreeN.zero) :=
  ⟨(bracketing_collapse one one one).2, (bracketing_collapse one one one).1⟩

theorem test_b0_fd_trivial (x : FDQ TreeN.zero) : x = oneFDQ := (arity_zero_fd x).1

theorem test_b0_decide : PresentedRel (mul (one : RawPrefixTerm TreeN.zero) zero) zero := by decide

/-! ## Arity one -/

theorem test_b1_nonzero_products : mulQ (bwdQ u1) (mulQ (fwdQ u1) (bwdQ u1)) ≠ zeroQ :=
  unary_mulQ_ne_zero (fun h => PrefixPartial.pair_ne_zero _ _ (congrArg evalPresented h))
    (fwd_bwd_asymmetry u1).2.2

theorem test_b1_asymmetry : mulQ (bwdQ u1) (fwdQ u1) = oneQ ∧ mulQ (fwdQ u1) (bwdQ u1) ≠ oneQ :=
  ⟨(fwd_bwd_asymmetry u1).1, (fwd_bwd_asymmetry u1).2.1⟩

theorem test_b1_length_iso : ∀ x y : FDQ TreeN.one, lenQ x = lenQ y → x = y := unary_length_iso.1

theorem test_b1_decide_cancel :
    PresentedRel (mul (bwd u1) (mul (fwd u1) (fwd u1))) (fwd u1) := by decide

theorem test_b1_decide_not_one : ¬ PresentedRel (mul (fwd u1) (bwd u1)) one := by decide

/-! ## Arity two -/

theorem test_b2_distinct : mulQ (bwdQ d0) (fwdQ d1) = zeroQ ∧ mulQ (fwdQ d1) (bwdQ d0) ≠ zeroQ :=
  ⟨(distinct_generators d01).1, (distinct_generators d01).2.2.2⟩

theorem test_b2_decide_zero : PresentedRel (mul (bwd d0) (fwd d1)) zero := by decide

theorem test_b2_decide_prefix :
    PresentedRel (mul (nfTerm [d0] [d1, d0]) (nfTerm [d1, d0] [])) (nfTerm [d0] []) := by decide

theorem test_b2_decide_distinct_nf : ¬ PresentedRel (nfTerm [d0] [d1]) (nfTerm [d1] [d0]) := by decide

theorem test_b2_history : mul (bwd d0) (fwd d0) ≠ one ∧ mk (mul (bwd d0) (fwd d0)) = (oneQ : PresentedPrefix TreeN.two) :=
  history_collapse d0

theorem test_b2_irred : IsIrredQ (fwdQ d1) := (isIrredQ_iff _).mpr ⟨d1, rfl⟩

theorem test_b2_not_irred : ¬ IsIrredQ (fwdWordQ [d0, d1]) := fun h => by
  obtain ⟨c, hc⟩ := (isIrredQ_iff _).mp h
  have e := congrArg evalPresented hc
  rw [evalPresented_fwdWordQ] at e
  injection e with e1 _
  injection e1 with _ e2
  exact nomatch e2

theorem test_b2_parent : ParentQS (wordQ [d0]) (wordQ [d1, d0]) := (parentQS_wordQ_iff _ _).mp ⟨d1, rfl⟩

theorem test_b2_depth : RootedRel.Anc ParentQS oneFDQ (wordQ [d1, d0, d1]) (TreeN.succ TreeN.two) :=
  (presTree_depth _ _).mpr rfl

theorem test_b2_maxidem : MaxProperIdemQ (mulQ (fwdQ d0) (bwdQ d0)) := (maxProperIdemQ_iff _).mpr ⟨d0, rfl⟩

theorem test_b2_distance : RDist ParentQS (wordQ [d0]) (wordQ [d1]) TreeN.two ↔
    natCast TreeN.two = globalR [d0] [d1] := rdistQ_globalR _ _ _

theorem test_b2_balance :
    fwdCount (mul (nfTerm [d0] [d1, d0]) (nfTerm [d1, d0] [])) = Word.depth [d0] + TreeN.two := rfl

/-! ## Arity four -/

theorem test_b4_distinct : mulQ (bwdQ h0) (fwdQ h1) = zeroQ := (distinct_generators h01).1

theorem test_b4_decide_long :
    PresentedRel (mul (mul (bwd h3) (fwd h3)) (mul (fwdWord [h1, h0]) (bwdWord [h1, h0])))
      (mul (fwd h1) (mul (fwd h0) (mul (bwd h0) (bwd h1)))) := by decide

theorem test_b4_length : lenQ (wordQ [h3, h1, h0]) = three := rfl

theorem test_b4_arity (ψ : PresAlgIso four four) : four = four := presented_arity_invariant ψ

theorem test_b4_automorphism (ψ : PresAlgIso four four) :
    ∃ (σ τ : Child four → Child four) (e1 : ∀ i, τ (σ i) = i) (e2 : ∀ i, σ (τ i) = i),
      ∀ x, ψ.fwd x = (presPermIso σ τ e1 e2).fwd x :=
  presented_automorphism_classification ψ

theorem test_b4_edge_resistance : globalR [h1] [h3, h1] = 𝟙 :=
  presQ_edge_resistance (x := wordQ [h1]) (y := wordQ [h3, h1]) ((parentQS_wordQ_iff _ _).mp ⟨h3, rfl⟩)

end LocalStar.PresentedPrefixTests

end
