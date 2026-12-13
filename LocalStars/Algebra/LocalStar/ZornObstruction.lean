module

public import LocalStar.ZornTransport

@[expose] public section

/-!
# Task 23 — Associativity and descent obstructions for the four-child Zorn algebra (M5, M7)

Conditional specialization: `Zorn.Z4` is defined only for the arity `four` (the existing
eight-dimensional Zorn carrier over `QStar`); nothing here is claimed for other arities.

**M5.**  `assoc_of_faithful_mul`: an injective multiplication-preserving map into an associative
magma forces associativity of the source (any carrier, no additive or norm hypotheses).
`zorn_no_faithful_assoc`: hence no injective multiplicative map `Z4 → A` into an associative
target exists; `zorn_assoc_collision`: every multiplicative map into an associative target
identifies an explicit pair of distinct elements (the two bracketings of a nonzero associator).
Both remaining hypotheses are necessary: `zorn_injectivity_needed` (the constant map to `Unit`)
and `zorn_associativity_needed` (the identity of `Z4`).  `opMul_assoc` proves that the local
labelled operator algebra `(Op b, opMul)` is associative for every `b`, so
`zorn_no_faithful_op_rep`: `Z4` has no faithful multiplicative representation on any local star
operator carrier.

**M7.**  `schurZ_no_induced_product`: there is no binary operation `m` on `Z4` whatsoever with
`schurZ (zmul z w) = m (schurZ z) (schurZ w)`; `schurZ_product_not_factors` is the same statement
in the fiber language (the `Info.Factors` predicate unfolded).  These strengthen the existing `schurZ_not_multiplicative` and
restate `schurZ_not_descends`.  They concern the algebraic map `schurZ` only, not the electrical
Schur reduction of response operators.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace Origin

open Zorn

/-- **Faithful multiplicative maps reflect associativity.** -/
theorem assoc_of_faithful_mul {X A : Type} (mulX : X → X → X) (mulA : A → A → A)
    (hA : ∀ a b c, mulA (mulA a b) c = mulA a (mulA b c)) (F : X → A)
    (hF : ∀ x y, F (mulX x y) = mulA (F x) (F y)) (hinj : ∀ x y, F x = F y → x = y) :
    ∀ x y z, mulX (mulX x y) z = mulX x (mulX y z) := fun x y z =>
  hinj _ _ (by rw [hF, hF, hF, hF, hA])

/-- **M5.**  No injective multiplication-preserving map from the Zorn algebra `Z4` into an
associative target exists. -/
theorem zorn_no_faithful_assoc {A : Type} (mulA : A → A → A)
    (hA : ∀ a b c, mulA (mulA a b) c = mulA a (mulA b c)) (F : Z4 → A)
    (hF : ∀ x y, F (zmul x y) = mulA (F x) (F y)) : ¬ (∀ x y, F x = F y → x = y) := fun hinj =>
  match not_associative with
  | ⟨x, y, z, h⟩ => h (assoc_of_faithful_mul zmul mulA hA F hF hinj x y z)

/-- **M5 (explicit loss).**  Every multiplicative map into an associative target identifies the
two distinct bracketings of some triple. -/
theorem zorn_assoc_collision {A : Type} (mulA : A → A → A)
    (hA : ∀ a b c, mulA (mulA a b) c = mulA a (mulA b c)) (F : Z4 → A)
    (hF : ∀ x y, F (zmul x y) = mulA (F x) (F y)) :
    ∃ x y z : Z4, zmul (zmul x y) z ≠ zmul x (zmul y z) ∧
      F (zmul (zmul x y) z) = F (zmul x (zmul y z)) :=
  match not_associative with
  | ⟨x, y, z, h⟩ => ⟨x, y, z, h, by rw [hF, hF, hF, hF, hA]⟩

/-- Injectivity cannot be dropped: the constant map to `Unit` is multiplicative into an
associative target. -/
theorem zorn_injectivity_needed :
    (∀ a b c : Unit, (fun _ _ => ()) ((fun (_ _ : Unit) => ()) a b) c =
        (fun (_ _ : Unit) => ()) a ((fun (_ _ : Unit) => ()) b c)) ∧
      (∀ x y : Z4, (fun _ => ()) (zmul x y) = (fun (_ _ : Unit) => ()) ((fun _ => ()) x) ((fun _ => ()) y)) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Associativity of the target cannot be dropped: the identity of `Z4` is injective and
multiplicative (into the nonassociative `Z4` itself). -/
theorem zorn_associativity_needed :
    (∀ x y : Z4, (fun z => z) (zmul x y) = zmul ((fun z => z) x) ((fun z => z) y)) ∧
      (∀ x y : Z4, (fun z => z) x = (fun z => z) y → x = y) ∧
      ¬ (∀ x y z : Z4, zmul (zmul x y) z = zmul x (zmul y z)) :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun h => match not_associative with
    | ⟨x, y, z, hn⟩ => hn (h x y z)⟩

/-! ## The local labelled operator algebra as an associative target (every arity) -/

/-- **Associativity of the local operator product** `opMul` on the labelled star carrier
`Op b = LV b → LV b → QStar` (finite sums `sumV`), for every arity `b`.  Not previously stated in
the repository. -/
theorem opMul_assoc {b : TreeN} (X Y Z : Op b) : opMul (opMul X Y) Z = opMul X (opMul Y Z) := by
  funext u w
  unfold opMul
  rw [sumV_congr (fun x => (sumV_mul_right (Z x w) (fun y => X u y * Y y x)).symm), sumV_swap]
  refine sumV_congr (fun y => ?_)
  rw [← sumV_mul_left]
  exact sumV_congr (fun x => mul_assoc _ _ _)

/-- **M5, instance.**  For every arity `b`, no injective map `Z4 → Op b` turns the Zorn product
into the composition of local labelled operators: the Zorn algebra has no faithful
multiplicative representation on any local star carrier. -/
theorem zorn_no_faithful_op_rep (b : TreeN) (F : Z4 → Op b)
    (hF : ∀ x y, F (zmul x y) = opMul (F x) (F y)) : ¬ (∀ x y, F x = F y → x = y) :=
  zorn_no_faithful_assoc opMul opMul_assoc F hF

/-! ## M7: the concrete projection `schurZ` -/

/-- **M7.**  No binary operation on `Z4` makes `schurZ` multiplicative: the Zorn product does
not descend along `schurZ` to *any* product on the image. -/
theorem schurZ_no_induced_product :
    ¬ ∃ m : Z4 → Z4 → Z4, ∀ z w, schurZ (zmul z w) = m (schurZ z) (schurZ w) := fun ⟨m, hm⟩ =>
  schurZ_not_descends (fun z z' w w' h₁ h₂ => by rw [hm, hm, h₁, h₂])

/-- **M7 (information form, `Info.Factors` unfolded).**  The reduced product `schurZ (z w)` is not reconstructible from
the pair of reductions `(schurZ z, schurZ w)`. -/
theorem schurZ_product_not_factors :
    ¬ ∀ p q : Z4 × Z4, (schurZ p.1, schurZ p.2) = (schurZ q.1, schurZ q.2) →
      schurZ (zmul p.1 p.2) = schurZ (zmul q.1 q.2) :=
  fun h => schurZ_not_descends (fun z z' w w' h₁ h₂ =>
    h (z, w) (z', w') (show (schurZ z, schurZ w) = (schurZ z', schurZ w') by rw [h₁, h₂]))

end Origin
end LocalStar
end
