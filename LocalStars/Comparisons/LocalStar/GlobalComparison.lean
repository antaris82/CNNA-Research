module

public import LocalStar.GlobalWordAction
public import LocalStar.GlobalLocalOperators
public import LocalStar.ZornObstruction
public import LocalStar.InformationDescent

@[expose] public section

/-!
# Task 24 — M15, §23, §24, §26. History, nonassociativity and canonicity in the global algebra

The global algebra `GEnd b` (module `GlobalFiniteEnd`) is imported here **separately** from the
Zorn, history and information modules; the lower global modules import none of them.

**Nonassociative algebras (§24, G10).**  Composition in `GEnd b` is associative (literally,
`GEnd.comp_assoc`).  Hence the existing obstruction `Origin.zorn_no_faithful_assoc` applies verbatim
(`zorn_no_faithful_global_literal`), and also in the extensional (setoid) form appropriate for
operators (`zorn_no_faithful_global`): no map `Z4 → GEnd b` that is multiplicative up to operator
equality is injective up to operator equality.  This excludes only *faithful multiplicative
subalgebras of this associative candidate*; it says nothing about nonassociative or multi-operation
candidates, non-multiplicative representations or derived products.

**Historical information (§23, G9).**  `histProd` is the ordered composition of a finite operator
sequence.  The associative algebra keeps order information (`history_order_retained`, `b ≥ 2`), and
for histories of primitive generator steps the final product recovers the complete history
(`generator_history_recovered`).  For general operator histories the final product forgets the
segmentation (`product_forgets_segmentation`), and the existing obstruction
`Origin.static_source_no_omega` (any source determined by the final static response cannot recover
`Ω`) is untouched (`static_response_history_obstruction`).

**Canonicity (§26).**  Alphabet relabelling `σ : CPerm b` acts on `F₀(b)` by the address
relabelling operator `relab σ` (`relab_point`), and the word action is equivariant:
`relab σ ∘ ShiftWord u = ShiftWord (σ u) ∘ relab σ` (`relab_shift`).

**Distinct candidate algebras (§14, G12).**  The projection onto the root coordinate is not a finite
combination of word shifts (`proj_not_shift_comb`, `b ≥ 1`): the shift-generated algebra is a proper
part of the global endomorphism algebra.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd Zorn

variable {b : TreeN}

/-! ## §24: the Zorn algebra and the associative global candidate -/

/-- **Literal form**: the Task 23 obstruction applied to the associative operator composition. -/
theorem zorn_no_faithful_global_literal (b : TreeN) (F : Z4 → GEnd b)
    (hF : ∀ x y, F (zmul x y) = GEnd.comp (F x) (F y)) : ¬ (∀ x y, F x = F y → x = y) :=
  Origin.zorn_no_faithful_assoc GEnd.comp GEnd.comp_assoc F hF

/-- **Extensional form (G10)**: no map from the Zorn algebra into the global operators that is
multiplicative up to operator equality is injective up to operator equality. -/
theorem zorn_no_faithful_global (b : TreeN) (F : Z4 → GEnd b)
    (hF : ∀ x y, Eqv (F (zmul x y)) (GEnd.comp (F x) (F y))) : ¬ (∀ x y, Eqv (F x) (F y) → x = y) :=
  fun hinj => match not_associative with
  | ⟨x, y, z, h⟩ => h (hinj _ _ (Eqv.trans (hF _ z) (Eqv.trans (GEnd.comp_congr (hF x y) (Eqv.refl _))
      (Eqv.trans (GEnd.comp_assoc_eqv _ _ _) (Eqv.trans (GEnd.comp_congr (Eqv.refl _) (hF y z).symm)
        (hF x _).symm)))))

/-- Every multiplicative map into the global operators identifies (up to operator equality) the
two distinct bracketings of some Zorn triple. -/
theorem zorn_global_collision (b : TreeN) (F : Z4 → GEnd b)
    (hF : ∀ x y, Eqv (F (zmul x y)) (GEnd.comp (F x) (F y))) :
    ∃ x y z : Z4, zmul (zmul x y) z ≠ zmul x (zmul y z) ∧
      Eqv (F (zmul (zmul x y) z)) (F (zmul x (zmul y z))) :=
  match not_associative with
  | ⟨x, y, z, h⟩ => ⟨x, y, z, h, Eqv.trans (hF _ z) (Eqv.trans (GEnd.comp_congr (hF x y) (Eqv.refl _))
      (Eqv.trans (GEnd.comp_assoc_eqv _ _ _) (Eqv.trans (GEnd.comp_congr (Eqv.refl _) (hF y z).symm)
        (hF x _).symm)))⟩

/-! ## §23: operator histories -/

/-- The ordered product `A₁ ∘ A₂ ∘ ⋯ ∘ Aₙ` of a finite operator history. -/
def histProd : List (GEnd b) → GEnd b
  | [] => id
  | A :: l => GEnd.comp A (histProd l)

/-- The final product of the generator history `u` (one generator step per letter) is the shift
of the word `u`. -/
theorem prodL_gen : (u : Word (Child b)) → Eqv (histProd (mapL shiftGen u)) (shiftWord u)
  | [] => shiftWord_nil.symm
  | c :: u => Eqv.trans (GEnd.comp_congr (Eqv.refl (shiftGen c)) (prodL_gen u)) (shiftWord_cons c u).symm

/-- **Generator histories are recovered from their final product**: equal final products of two
primitive generator histories force equal histories (letter by letter, in order). -/
theorem generator_history_recovered {u v : Word (Child b)}
    (h : Eqv (histProd (mapL shiftGen u)) (histProd (mapL shiftGen v))) : u = v :=
  shiftWord_injective (Eqv.trans (prodL_gen u).symm (Eqv.trans h (prodL_gen v)))

/-- **Associativity does not erase order** (`b ≥ 2`): the two orders of two distinct generator
steps have different final products. -/
theorem history_order_retained {c d : Child b} (h : c ≠ d) :
    ¬ Eqv (histProd [shiftGen c, shiftGen d]) (histProd [shiftGen d, shiftGen c]) := fun e =>
  shiftGen_noncomm h (Eqv.trans (GEnd.comp_congr (Eqv.refl _) (Eqv.refl _)) e)

/-- **The final product forgets the segmentation of a general history**: the one-step history
`[A ∘ B]` and the two-step history `[A, B]` are different records with the same final product. -/
theorem product_forgets_segmentation (A B : GEnd b) :
    [GEnd.comp A B] ≠ [A, B] ∧ Eqv (histProd [GEnd.comp A B]) (histProd [A, B]) :=
  ⟨fun e => (nomatch (List.cons.inj e).2), Eqv.refl _⟩

/-- The existing history obstruction is unaffected by the global candidate: no source determined
by the final static response recovers the second-order observable `Ω` (any arity, two distinct
children). -/
theorem static_response_history_obstruction {W : Type} (v : Word (Child b)) {i j : Child b}
    (hij : i ≠ j) (σ : LocalHistory b → W) (hσ : Info.Factors (HistInfo.respMap (b := b)) σ) :
    ¬ Info.Factors σ HistInfo.omegaObs :=
  Origin.static_source_no_omega v hij σ hσ

/-! ## §26: alphabet relabelling equivariance -/

theorem mapL_fb (σ : CPerm b) : (x : Word (Child b)) → mapL σ.fwd (mapL σ.bwd x) = x
  | [] => rfl
  | c :: x => by
    show σ.fwd (σ.bwd c) :: mapL σ.fwd (mapL σ.bwd x) = c :: x
    rw [σ.fb c, mapL_fb σ x]

theorem mapL_bf (σ : CPerm b) : (x : Word (Child b)) → mapL σ.bwd (mapL σ.fwd x) = x
  | [] => rfl
  | c :: x => by
    show σ.bwd (σ.fwd c) :: mapL σ.bwd (mapL σ.fwd x) = c :: x
    rw [σ.bf c, mapL_bf σ x]

/-- The address relabelling operator `(relab σ f)(x) = f(σ⁻¹ x)`. -/
def relab (σ : CPerm b) : GEnd b where
  app := fun f => ⟨fun x => f.fn (mapL σ.bwd x), mapL (mapL σ.fwd) f.supp, fun x hx =>
    f.vanish _ (fun h => hx (by rw [← mapL_fb σ x]; exact inL_mapL (mapL σ.fwd) h))⟩
  congr := fun _ _ h x => h _
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl

/-- Relabelling sends `δ_w` to `δ_{σ w}`. -/
theorem relab_point (σ : CPerm b) (w : Word (Child b)) :
    FinPot.Eqv ((relab σ).app (pointPot w)) (pointPot (mapL σ.fwd w)) := fun x => by
  show pt w (mapL σ.bwd x) = pt (mapL σ.fwd w) x
  match decEq x (mapL σ.fwd w) with
  | isTrue h => rw [h, mapL_bf, pt_self, pt_self]
  | isFalse h =>
    rw [pt_ne h, pt_ne (fun e => h (by rw [← e, mapL_fb]))]

/-- **Equivariance of the word action**: `relab σ ∘ ShiftWord u = ShiftWord (σ u) ∘ relab σ`. -/
theorem relab_shift (σ : CPerm b) (u : Word (Child b)) :
    Eqv (GEnd.comp (relab σ) (shiftWord u)) (GEnd.comp (shiftWord (mapL σ.fwd u)) (relab σ)) :=
  ext_point fun w x => by
    show ((relab σ).app ((shiftWord u).app (pointPot w))).fn x =
      ((shiftWord (mapL σ.fwd u)).app ((relab σ).app (pointPot w))).fn x
    rw [(relab σ).congr _ _ (shiftWord_point u w) x, relab_point,
      (shiftWord (mapL σ.fwd u)).congr _ _ (relab_point σ w) x, shiftWord_point (mapL σ.fwd u) _ x,
      mapL_appL]

/-! ## §14 / G12: the shift-generated algebra is a proper part of the candidate -/

/-- **The coordinate projection onto the root is not a finite combination of word shifts**
(`b ≥ 1`): the algebra spanned by the primitive shifts (D) is strictly smaller than the global
endomorphism algebra (C), so "the algebra generated by the primitive operations" is not determined
without further choices. -/
theorem proj_not_shift_comb (c : Child b) (l : List (Word (Child b))) (a : Word (Child b) → QStar) :
    ¬ Eqv (projS [[]]) (shiftComb l a) := fun h => by
  have hr : memB ([] : Word (Child b)) [[]] = true := memB_true (Or.inl rfl)
  have hc : memB ([c] : Word (Child b)) [[]] = false :=
    memB_false (fun h' => match h' with | Or.inl e => nomatch e | Or.inr f => f)
  have e1 := (h (pointPot []) []).trans (shiftComb_root l a [])
  rw [projS_fn, hr, ind_true, one_mul, pointPot_self, lincomb_fn] at e1
  have e2 := h (pointPot [c]) [c]
  rw [projS_fn, hc, ind_false, zero_mul] at e2
  have e3 : ((shiftComb l a).app (pointPot [c])).fn [c] = sumL l (fun u => a u * pt u []) := by
    unfold shiftComb
    rw [gsum_fn]
    refine sumL_congr fun u _ => ?_
    show a u * ((shiftWord u).app (pointPot [c])).fn [c] = a u * pt u []
    rw [shiftWord_point u [c] [c]]
    show a u * pt (appL u [c]) [c] = a u * pt u []
    match decEq u [] with
    | isTrue hu =>
      rw [hu]
      show a [] * pt [c] [c] = a [] * pt [] []
      rw [pt_self, pt_self]
    | isFalse hu =>
      have h1 : ([c] : Word (Child b)) ≠ appL u [c] :=
        fun e => hu (WordAlg.appL_right_cancel (u := []) (v := u) (w := [c]) e).symm
      rw [pt_ne h1, pt_ne (fun e => hu e.symm)]
  rw [e3, ← e1] at e2
  exact one_ne_zero' e2.symm

end GlobalOp

end LocalStar
end
