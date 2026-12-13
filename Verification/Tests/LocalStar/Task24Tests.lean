module

public import LocalStar.GlobalLaplacian
public import LocalStar.GlobalComparison

@[expose] public section

/-!
# Task 24 — kernel-checked controls for the global operator candidate

Concrete instances at arities zero, one, two and four, at root and nonroot centers, with grounded
data and with zero / one / multiple coordinates.  They are regression evidence and do not replace
the universal theorems of `GlobalFiniteEnd`, `GlobalWordAction`, `GlobalLocalOperators`,
`GlobalLaplacian` and `GlobalComparison`.  (Controls for `GlobalResponses` are its universal
theorems; that module sits at the import-depth budget and cannot be imported by a test module.)
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task24Tests

open Energy FTree Ground GlobalOp GEnd

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

theorem d01 : d0 ≠ d1 := fun e => nomatch congrArg Child.idx e
theorem h01 : h0 ≠ h1 := fun e => nomatch congrArg Child.idx e

/-! ## Arity zero: the degenerate carrier -/

theorem test_b0_scalar (A : GEnd TreeN.zero) : Eqv A (scalar (ent A [] [])) := arity_zero_scalar A

theorem test_b0_comm (A B : GEnd TreeN.zero) : Eqv (GEnd.comp A B) (GEnd.comp B A) := arity_zero_comm A B

theorem test_b0_shift (u : Word (Child TreeN.zero)) : Eqv (shiftWord u) id := arity_zero_shift u

theorem test_b0_unital : Eqv (embStar ([] : Word (Child TreeN.zero)) opOne) id := arity_zero_embStar_one

theorem test_b0_id_finite : Eqv (id : GEnd TreeN.zero) (matExt [[]] idM) := arity_zero_id_finite

/-! ## Arity one -/

/-- The four distinct addresses `u1^k`, `k < 4`, give linearly independent point potentials. -/
theorem test_b1_indep (coeff : Word (Child TreeN.one) → QStar)
    (h : FinPot.Eqv (lincomb (rayList u1 four) coeff) FinPot.zero) :
    ∀ k, TreeN.PathLT k four → coeff (rayW u1 k) = 𝟘 :=
  (ray_family_indep u1 four).2.2.2 coeff h

theorem test_b1_comm (u v : Word (Child TreeN.one)) :
    Eqv (GEnd.comp (shiftWord u) (shiftWord v)) (GEnd.comp (shiftWord v) (shiftWord u)) :=
  arity_one_shift_comm u v

theorem test_b1_not_unital : ¬ Eqv (embStar ([] : Word (Child TreeN.one)) opOne) id :=
  embStar_one_not_id [] u1

/-- Parent–child interaction at arity one, root center and nonroot center. -/
theorem test_b1_parent_child_root :
    ¬ Eqv (GEnd.comm (embStar ([] : Word (Child TreeN.one)) lapMat) (embStar [u1] lapMat)) zero :=
  parent_child_comm_ne [] u1

theorem test_b1_parent_child_nonroot :
    ¬ Eqv (GEnd.comm (embStar ([u1] : Word (Child TreeN.one)) lapMat) (embStar [u1, u1] lapMat)) zero :=
  parent_child_comm_ne [u1] u1

theorem test_b1_compress : ¬ Eqv
    (compress [[]] (GEnd.comp (embStar [] (unitM LV.center (LV.leaf u1))) (embStar [] (unitM (LV.leaf u1) LV.center))))
    (GEnd.comp (compress [[]] (embStar [] (unitM LV.center (LV.leaf u1))))
      (compress [[]] (embStar [] (unitM (LV.leaf u1) LV.center)))) :=
  compress_not_mul u1

/-! ## Arity two -/

theorem test_b2_noncomm :
    ¬ Eqv (GEnd.comp (shiftGen d0) (shiftGen d1)) (GEnd.comp (shiftGen d1) (shiftGen d0)) :=
  shiftGen_noncomm d01

theorem test_b2_not_all_comm :
    ¬ ∀ u v : Word (Child TreeN.two),
      Eqv (GEnd.comp (shiftWord u) (shiftWord v)) (GEnd.comp (shiftWord v) (shiftWord u)) :=
  fun h => d01 (shift_comm_iff.mp h d0 d1)

theorem test_b2_sibling_comm (X Y : Op TreeN.two) :
    Eqv (GEnd.comm (embStar [d0] X) (embStar [d1] Y)) zero := sibling_comm_zero [] d01 X Y

theorem test_b2_history : ¬ Eqv (histProd [shiftGen d0, shiftGen d1]) (histProd [shiftGen d1, shiftGen d0]) :=
  history_order_retained d01

theorem test_b2_word_faithful : ¬ Eqv (shiftWord [d0, d1]) (shiftWord [d1, d0]) :=
  (shiftWord_separates (WordAlg.two_letter_order d01)).1

/-! ## Arity four -/

theorem test_b4_noncomm :
    ¬ Eqv (GEnd.comp (shiftGen h0) (shiftGen h1)) (GEnd.comp (shiftGen h1) (shiftGen h0)) :=
  shiftGen_noncomm h01

theorem test_b4_shift_point (w : Word (Child four)) :
    FinPot.Eqv ((shiftGen h1).app (pointPot w)) (pointPot (h1 :: w)) := shiftGen_point h1 w

theorem test_b4_parent_child_entry :
    ((GEnd.comm (embStar ([h0] : Word (Child four)) lapMat) (embStar [h1, h0] lapMat)).app
      (pointPot [h0, h1, h0])).fn [h0] = 𝟙 :=
  parent_child_comm_entry [h0] h1 h0

theorem test_b4_lap_not_finite (S : List (Word (Child four))) (M : Word (Child four) → Word (Child four) → QStar) :
    ¬ Eqv lapOp (matExt S M) := lap_not_finite_support h0 S M

theorem test_b4_id_not_finite (S : List (Word (Child four))) (M : Word (Child four) → Word (Child four) → QStar) :
    ¬ Eqv id (matExt S M) := id_not_finite_support h0 S M

theorem test_b4_support_not_enough :
    actT (Tfull four TreeN.zero) (pointPot []).fn [h0] ≠ (lapOp.app (pointPot [])).fn [h0] :=
  (support_not_enough h0).2

/-- Grounded data: `δ_[h0]` vanishes from depth two, so `T_2` reproduces `L∞ δ_[h0]` everywhere. -/
theorem test_b4_lap_compat (x : Word (Child four)) :
    actT (Tfull four TreeN.two) (pointPot [h0]).fn x = (lapOp.app (pointPot [h0])).fn x :=
  lap_eq_actT (pointPot [h0]) (fun y hy => pointPot_ne (fun e => by
    rw [e] at hy
    exact TreeN.not_lt_of_le hy (TreeN.lt_succ_self TreeN.one))) x

theorem test_b4_energy (f : FinPot four) : pair0 f (lapOp.app f) = energy0 f := pair0_lap f

theorem test_b4_zorn (F : Zorn.Z4 → GEnd four)
    (hF : ∀ x y, Eqv (F (Zorn.zmul x y)) (GEnd.comp (F x) (F y))) : ¬ (∀ x y, Eqv (F x) (F y) → x = y) :=
  zorn_no_faithful_global four F hF

/-- Zero / one / multiple retained coordinates: the zero extension over the empty list is the zero
operator, over one coordinate it is a rank-one coordinate operator, and the star assembly holds for
the multi-vertex full subtree `T_1`. -/
theorem test_matExt_empty (M : Word (Child four) → Word (Child four) → QStar) : Eqv (matExt [] M) zero :=
  fun _ _ => mul_zero _

theorem test_matExt_one (M : Word (Child four) → Word (Child four) → QStar) :
    ent (matExt [[]] M) [] [] = M [] [] :=
  matExt_entry (show NodupL ([[]] : List (Word (Child four))) from ⟨fun h => h, trivial⟩) M (Or.inl rfl) (Or.inl rfl)

theorem test_b4_assembly :
    Eqv (matExt (Tfull four TreeN.one).verts (lapT (Tfull four TreeN.one)))
      (gsum (Tfull four TreeN.one).verts (fun v => embStar v (respR (present (Tfull four TreeN.one) v)))) :=
  lapT_embStar_assembly _

end LocalStar.Task24Tests
end
