module

public import LocalStar.ScalarFreePrefix
public import LocalStar.PresentedPrefixRelations

@[expose] public section

/-!
# Task 28 — soundness, completeness and the isomorphism `PresentedPrefix b ≅ PrefixPartial b`

Source dependencies: the independent presentation (`LocalStar.PresentedPrefixRelations`) and the
established scalar-free carrier (`LocalStar.ScalarFreePrefix`).  The word-pair carrier enters
**only here**, in the comparison theorems; it is not used by the presentation.

* `evalRaw`: semantic evaluation of raw expressions (structural recursion); soundness for every
  elementary relation (`evalRaw_step`) and for the generated congruence (`evalRaw_sound`);
  `evalPresented` descends through the quotient (`Quotient.lift`).
* The presented algebra is a monoid with zero carrying polycyclic generators (`presMonoid`,
  `presGens`), so the **Task 26 universal map** `polyEval (presGens b)` is a homomorphism
  `ofPP : PrefixPartial b → PresentedPrefix b` (`polyEval_isHom`).  `ofPP ∘ evalPresented = id` is
  proved by induction on raw expressions (`ofPP_evalRaw`); `evalPresented ∘ ofPP = id` by
  `polyEval_unique` and `polyEval_self`.
* **Completeness** (`completeness`): `evalRaw t = evalRaw u → PresentedRel t u`; with soundness,
  `rel_iff_eval`.  Surjectivity (`evalPresented_surjective`) with explicit witnesses `nfTerm u v`
  and `zero`.
* The isomorphism of monoids with zero `presIso b : PresIso b` (I1–I8).
* Normal forms N1–N5 (`canonTerm`), the decision procedure (`decPP`, `decPresentedRel`,
  `decEqPresented`) W1–W5, the universal property U1–U6 (`presLift`), arity cases `b = 0, 1, ≥ 2`,
  and information loss (raw history versus class).
-/

open TreeN ListOps

namespace LocalStar

namespace PresentedPrefix

open RawPrefixTerm

variable {b : TreeN}

/-! ## §8. Semantic evaluation and soundness -/

/-- **Semantic evaluation** of raw expressions into the established `PrefixPartial b`. -/
def evalRaw : RawPrefixTerm b → PrefixPartial b
  | RawPrefixTerm.zero => PrefixPartial.zero
  | RawPrefixTerm.one => PrefixPartial.one
  | RawPrefixTerm.fwd c => PrefixPartial.pair [c] []
  | RawPrefixTerm.bwd c => PrefixPartial.pair [] [c]
  | RawPrefixTerm.mul t u => PrefixPartial.mulP (evalRaw t) (evalRaw u)

/-- **Soundness for every elementary defining relation.** -/
theorem evalRaw_step {t u : RawPrefixTerm b} (h : PresentedStep t u) : evalRaw t = evalRaw u := by
  cases h with
  | assoc x y z => exact PrefixPartial.mulP_assoc _ _ _
  | one_left x => exact PrefixPartial.one_mulP _
  | one_right x => exact PrefixPartial.mulP_one _
  | zero_left x => exact PrefixPartial.zero_mulP _
  | zero_right x => exact PrefixPartial.mulP_zero _
  | match_gen c => exact PrefixPartial.mulP_eq_mid [] [c] []
  | distinct_gen c d h => exact (PrefixPartial.distinct_children_zero_product h).1

/-- **Soundness for the whole generated congruence.** -/
theorem evalRaw_sound {t u : RawPrefixTerm b} (h : PresentedRel t u) : evalRaw t = evalRaw u := by
  induction h with
  | step h => exact evalRaw_step h
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul_left u _ ih => exact congrArg (fun p => PrefixPartial.mulP p (evalRaw u)) ih
  | mul_right t _ ih => exact congrArg (fun p => PrefixPartial.mulP (evalRaw t) p) ih

/-- The evaluation of presented classes, descended through the quotient. -/
def evalPresented : PresentedPrefix b → PrefixPartial b :=
  Quotient.lift evalRaw (fun _ _ h => evalRaw_sound h)

theorem evalPresented_mk (t : RawPrefixTerm b) : evalPresented (mk t) = evalRaw t := rfl

theorem evalPresented_zeroQ : evalPresented (zeroQ : PresentedPrefix b) = PrefixPartial.zero := rfl

theorem evalPresented_oneQ : evalPresented (oneQ : PresentedPrefix b) = PrefixPartial.one := rfl

theorem evalPresented_fwdQ (c : Child b) : evalPresented (fwdQ c) = PrefixPartial.pair [c] [] := rfl

theorem evalPresented_bwdQ (c : Child b) : evalPresented (bwdQ c) = PrefixPartial.pair [] [c] := rfl

theorem evalPresented_mulQ (x y : PresentedPrefix b) :
    evalPresented (mulQ x y) = PrefixPartial.mulP (evalPresented x) (evalPresented y) := by
  induction x using ind
  induction y using ind
  rfl

theorem evalRaw_invRaw : (t : RawPrefixTerm b) → evalRaw (invRaw t) = PrefixPartial.invP (evalRaw t)
  | RawPrefixTerm.zero => rfl
  | RawPrefixTerm.one => rfl
  | RawPrefixTerm.fwd _ => rfl
  | RawPrefixTerm.bwd _ => rfl
  | RawPrefixTerm.mul t u => by
    show PrefixPartial.mulP (evalRaw (invRaw u)) (evalRaw (invRaw t)) =
      PrefixPartial.invP (PrefixPartial.mulP (evalRaw t) (evalRaw u))
    rw [evalRaw_invRaw t, evalRaw_invRaw u, PrefixPartial.invP_mulP]

/-- **I8**: the inverse operations correspond. -/
theorem evalPresented_invQ (x : PresentedPrefix b) :
    evalPresented (invQ x) = PrefixPartial.invP (evalPresented x) := by
  induction x using ind
  exact evalRaw_invRaw _

theorem evalRaw_fwdWord : (u : Word (Child b)) → evalRaw (fwdWord u) = PrefixPartial.pair u []
  | [] => rfl
  | c :: u => by
    show PrefixPartial.mulP (PrefixPartial.pair [c] []) (evalRaw (fwdWord u)) = _
    rw [evalRaw_fwdWord u]
    exact (PrefixPartial.pair_fwd_cons c u).symm

theorem evalRaw_bwdWord : (v : Word (Child b)) → evalRaw (bwdWord v) = PrefixPartial.pair [] v
  | [] => rfl
  | c :: v => by
    show PrefixPartial.mulP (evalRaw (bwdWord v)) (PrefixPartial.pair [] [c]) = _
    rw [evalRaw_bwdWord v]
    exact (PrefixPartial.pair_bwd_cons c v).symm

theorem evalRaw_nfTerm (u v : Word (Child b)) : evalRaw (nfTerm u v) = PrefixPartial.pair u v := by
  show PrefixPartial.mulP (evalRaw (fwdWord u)) (evalRaw (bwdWord v)) = _
  rw [evalRaw_fwdWord, evalRaw_bwdWord]
  exact (PrefixPartial.pair_factor u v).symm

/-! ## §9. Surjectivity -/

/-- **Surjectivity** with explicit witnesses: `zero` for `zero`, `S(u) R(v)` for `pair u v`. -/
theorem evalPresented_surjective (p : PrefixPartial b) : ∃ x : PresentedPrefix b, evalPresented x = p := by
  cases p with
  | zero => exact ⟨zeroQ, rfl⟩
  | pair u v => exact ⟨nfQ u v, evalRaw_nfTerm u v⟩

/-! ## The presented algebra as a monoid with zero carrying polycyclic generators -/

/-- The presented algebra as a `MonoidZeroData` (the Task 26 target interface). -/
def presMonoid (b : TreeN) : PrefixPartial.MonoidZeroData (PresentedPrefix b) :=
  ⟨⟨mulQ, oneQ, mulQ_assoc, oneQ_mulQ, mulQ_oneQ⟩, zeroQ, zeroQ_mulQ, mulQ_zeroQ⟩

/-- The presented generators `S_c = [fwd c]`, `R_c = [bwd c]` as Task 26 `PolyGens`. -/
def presGens (b : TreeN) : PrefixPartial.PolyGens (PresentedPrefix b) (presMonoid b) b :=
  ⟨fwdQ, bwdQ, bwdQ_fwdQ, fun _ _ h => bwdQ_fwdQ_ne h⟩

/-- The inverse comparison map: the Task 26 universal evaluation into the presented algebra. -/
def ofPP : PrefixPartial b → PresentedPrefix b := PrefixPartial.polyEval (presGens b)

theorem ofPP_hom :
    ofPP (PrefixPartial.zero : PrefixPartial b) = zeroQ ∧ ofPP (PrefixPartial.one : PrefixPartial b) = oneQ ∧
    ∀ p q : PrefixPartial b, ofPP (PrefixPartial.mulP p q) = mulQ (ofPP p) (ofPP q) :=
  PrefixPartial.polyEval_isHom (presGens b)

theorem sW_presGens : (u : Word (Child b)) → PrefixPartial.sW (presGens b) u = fwdWordQ u
  | [] => rfl
  | c :: u => by
    show mulQ (fwdQ c) (PrefixPartial.sW (presGens b) u) = fwdWordQ (c :: u)
    rw [sW_presGens u]
    rfl

theorem rW_presGens : (v : Word (Child b)) → PrefixPartial.rW (presGens b) v = bwdWordQ v
  | [] => rfl
  | c :: v => by
    show mulQ (PrefixPartial.rW (presGens b) v) (bwdQ c) = bwdWordQ (c :: v)
    rw [rW_presGens v]
    rfl

theorem ofPP_pair (u v : Word (Child b)) : ofPP (PrefixPartial.pair u v) = nfQ u v := by
  show mulQ (PrefixPartial.sW (presGens b) u) (PrefixPartial.rW (presGens b) v) = nfQ u v
  rw [sW_presGens, rW_presGens]
  rfl

/-- Every raw expression is equal, in the presented algebra, to the image of its semantic value. -/
theorem ofPP_evalRaw : (t : RawPrefixTerm b) → ofPP (evalRaw t) = mk t
  | RawPrefixTerm.zero => rfl
  | RawPrefixTerm.one => ofPP_hom.2.1
  | RawPrefixTerm.fwd c => (PrefixPartial.polyEval_gens (presGens b) c).1
  | RawPrefixTerm.bwd c => (PrefixPartial.polyEval_gens (presGens b) c).2
  | RawPrefixTerm.mul t u => by
    show ofPP (PrefixPartial.mulP (evalRaw t) (evalRaw u)) = mulQ (mk t) (mk u)
    rw [ofPP_hom.2.2, ofPP_evalRaw t, ofPP_evalRaw u]

/-- **I1** (left inverse). -/
theorem ofPP_evalPresented (x : PresentedPrefix b) : ofPP (evalPresented x) = x := by
  induction x using ind
  exact ofPP_evalRaw _

/-- **I2** (right inverse), from `polyEval_unique` and `polyEval_self`. -/
theorem evalPresented_ofPP (p : PrefixPartial b) : evalPresented (ofPP p) = p := by
  have h := PrefixPartial.polyEval_unique (PrefixPartial.prefixGens b) (fun q => evalPresented (ofPP q))
    (by show evalPresented (ofPP PrefixPartial.zero) = _; rw [ofPP_hom.1]; rfl)
    (by show evalPresented (ofPP PrefixPartial.one) = _; rw [ofPP_hom.2.1]; rfl)
    (fun p q => by
      show evalPresented (ofPP (PrefixPartial.mulP p q)) =
        PrefixPartial.mulP (evalPresented (ofPP p)) (evalPresented (ofPP q))
      rw [ofPP_hom.2.2, evalPresented_mulQ])
    (fun c => by
      show evalPresented (ofPP (PrefixPartial.pair [c] [])) = _
      rw [ofPP, (PrefixPartial.polyEval_gens (presGens b) c).1]; rfl)
    (fun c => by
      show evalPresented (ofPP (PrefixPartial.pair [] [c])) = _
      rw [ofPP, (PrefixPartial.polyEval_gens (presGens b) c).2]; rfl) p
  rw [PrefixPartial.polyEval_self] at h
  exact h

/-- **I6**: injectivity. -/
theorem evalPresented_injective {x y : PresentedPrefix b} (h : evalPresented x = evalPresented y) : x = y := by
  rw [← ofPP_evalPresented x, ← ofPP_evalPresented y, h]

/-! ## §10. Completeness of the presentation -/

/-- **Completeness**: semantically equal raw expressions are related by the explicitly generated
congruence. -/
theorem completeness {t u : RawPrefixTerm b} (h : evalRaw t = evalRaw u) : PresentedRel t u :=
  (mk_eq_iff t u).mp (by rw [← ofPP_evalRaw t, ← ofPP_evalRaw u, h])

/-- **Soundness and completeness**: the presentation relation is exactly semantic equality. -/
theorem rel_iff_eval (t u : RawPrefixTerm b) : PresentedRel t u ↔ evalRaw t = evalRaw u :=
  ⟨evalRaw_sound, completeness⟩

/-- The kernel of the evaluation contains no identification beyond the generated ones. -/
theorem kernel_trivial (t u : RawPrefixTerm b) : evalRaw t = evalRaw u ↔ mk t = mk u :=
  ⟨fun h => mk_sound (completeness h), fun h => evalRaw_sound ((mk_eq_iff t u).mp h)⟩

/-! ## §11. The isomorphism of monoids with zero -/

/-- An isomorphism of monoids with zero (and inverse operation) between the presented algebra and
the established `PrefixPartial b`. -/
structure PresIso (b : TreeN) where
  toPP : PresentedPrefix b → PrefixPartial b
  fromPP : PrefixPartial b → PresentedPrefix b
  left_inv : ∀ x, fromPP (toPP x) = x
  right_inv : ∀ p, toPP (fromPP p) = p
  map_mul : ∀ x y, toPP (mulQ x y) = PrefixPartial.mulP (toPP x) (toPP y)
  map_one : toPP oneQ = PrefixPartial.one
  map_zero : toPP zeroQ = PrefixPartial.zero
  map_inv : ∀ x, toPP (invQ x) = PrefixPartial.invP (toPP x)

/-- **The central acceptance theorem**: `PresentedPrefix b ≅ PrefixPartial b`. -/
def presIso (b : TreeN) : PresIso b :=
  ⟨evalPresented, ofPP, ofPP_evalPresented, evalPresented_ofPP, evalPresented_mulQ, rfl, rfl,
    evalPresented_invQ⟩

/-- **I1–I8** in one statement. -/
theorem presIso_laws :
    (∀ x : PresentedPrefix b, ofPP (evalPresented x) = x) ∧
    (∀ p : PrefixPartial b, evalPresented (ofPP p) = p) ∧
    (∀ x y : PresentedPrefix b, evalPresented (mulQ x y) = PrefixPartial.mulP (evalPresented x) (evalPresented y)) ∧
    evalPresented (oneQ : PresentedPrefix b) = PrefixPartial.one ∧
    evalPresented (zeroQ : PresentedPrefix b) = PrefixPartial.zero ∧
    (∀ x y : PresentedPrefix b, evalPresented x = evalPresented y → x = y) ∧
    (∀ p : PrefixPartial b, ∃ x, evalPresented x = p) ∧
    (∀ x : PresentedPrefix b, evalPresented (invQ x) = PrefixPartial.invP (evalPresented x)) :=
  ⟨ofPP_evalPresented, evalPresented_ofPP, evalPresented_mulQ, rfl, rfl,
    fun _ _ h => evalPresented_injective h, evalPresented_surjective, evalPresented_invQ⟩

theorem ofPP_mul (p q : PrefixPartial b) : ofPP (PrefixPartial.mulP p q) = mulQ (ofPP p) (ofPP q) :=
  ofPP_hom.2.2 p q

theorem ofPP_invP (p : PrefixPartial b) : ofPP (PrefixPartial.invP p) = invQ (ofPP p) :=
  evalPresented_injective (by rw [evalPresented_invQ, evalPresented_ofPP, evalPresented_ofPP])

/-! ## Inverse-monoid laws transported -/

theorem invQ_law (x : PresentedPrefix b) : mulQ (mulQ x (invQ x)) x = x :=
  evalPresented_injective (by
    rw [evalPresented_mulQ, evalPresented_mulQ, evalPresented_invQ]
    exact PrefixPartial.mulP_inv_mulP _)

/-! ## §12. Normal forms -/

/-- The canonical representative: `zero`, or `S(u) R(v)`. -/
def canonTerm : PrefixPartial b → RawPrefixTerm b
  | PrefixPartial.zero => RawPrefixTerm.zero
  | PrefixPartial.pair u v => nfTerm u v

theorem evalRaw_canonTerm (p : PrefixPartial b) : evalRaw (canonTerm p) = p := by
  cases p with
  | zero => rfl
  | pair u v => exact evalRaw_nfTerm u v

theorem canonTerm_injective {p q : PrefixPartial b} (h : canonTerm p = canonTerm q) : p = q := by
  rw [← evalRaw_canonTerm p, ← evalRaw_canonTerm q, h]

theorem mk_canonTerm (p : PrefixPartial b) : mk (canonTerm p) = ofPP p := by
  cases p with
  | zero => rfl
  | pair u v => exact (ofPP_pair u v).symm

/-- **N1** (raw level): every raw expression is presentation-equivalent to the canonical
representative of its value. -/
theorem normal_form_exists (t : RawPrefixTerm b) : PresentedRel t (canonTerm (evalRaw t)) :=
  completeness (evalRaw_canonTerm _).symm

/-- **N1** (class level): every presented element is `zero` or `S(u) R(v)`. -/
theorem normal_form_cases (x : PresentedPrefix b) : x = zeroQ ∨ ∃ u v, x = nfQ u v := by
  rw [← ofPP_evalPresented x]
  cases evalPresented x with
  | zero => exact Or.inl rfl
  | pair u v => exact Or.inr ⟨u, v, ofPP_pair u v⟩

/-- **N2**: the semantic pair of a nonzero normal form is unique. -/
theorem nfQ_injective {u v u' v' : Word (Child b)} (h : nfQ u v = nfQ u' v') : u = u' ∧ v = v' :=
  PrefixPartial.pair_inj (by rw [← evalRaw_nfTerm u v, ← evalRaw_nfTerm u' v']; exact congrArg evalPresented h)

/-- **N3**: zero has no nonzero normal form. -/
theorem zeroQ_ne_nfQ (u v : Word (Child b)) : zeroQ ≠ nfQ u v := fun h =>
  PrefixPartial.pair_ne_zero u v ((evalRaw_nfTerm u v).symm.trans (congrArg evalPresented h).symm)

/-- **N4**: equality of presented classes is equality of canonical normal forms. -/
theorem eq_iff_canon (x y : PresentedPrefix b) :
    x = y ↔ canonTerm (evalPresented x) = canonTerm (evalPresented y) :=
  ⟨fun h => by rw [h], fun h => evalPresented_injective (canonTerm_injective h)⟩

/-- **N5**: multiplication of normal forms is the prefix-comparison multiplication. -/
theorem nfQ_mul (u v x y : Word (Child b)) :
    mulQ (nfQ u v) (nfQ x y) = mk (canonTerm (PrefixPartial.mulP (PrefixPartial.pair u v) (PrefixPartial.pair x y))) := by
  rw [mk_canonTerm, ofPP_mul, ofPP_pair, ofPP_pair]

/-- **N5**, case A of the prefix comparison. -/
theorem nfQ_mul_ext (u v z y : Word (Child b)) : mulQ (nfQ u v) (nfQ (appL v z) y) = nfQ (appL u z) y := by
  rw [← ofPP_pair, ← ofPP_pair, ← ofPP_pair, ← ofPP_mul, PrefixPartial.mulP_ext]

/-- **N5**, case B of the prefix comparison. -/
theorem nfQ_mul_ret (u x z y : Word (Child b)) : mulQ (nfQ u (appL x z)) (nfQ x y) = nfQ u (appL y z) := by
  rw [← ofPP_pair, ← ofPP_pair, ← ofPP_pair, ← ofPP_mul, PrefixPartial.mulP_ret]

/-- **N5**, case C of the prefix comparison. -/
theorem nfQ_mul_incomp (u y : Word (Child b)) {v x : Word (Child b)}
    (h : ∀ s t : Word (Child b), appL v s ≠ appL x t) : mulQ (nfQ u v) (nfQ x y) = zeroQ := by
  rw [← ofPP_pair, ← ofPP_pair, ← ofPP_mul, PrefixPartial.mulP_incomp u y h]
  rfl

/-! ## §13. The constructive word problem -/

/-- Decidable equality of `PrefixPartial b` by structural recursion and primitive child equality. -/
def decPP : (p q : PrefixPartial b) → Decidable (p = q)
  | PrefixPartial.zero, PrefixPartial.zero => isTrue rfl
  | PrefixPartial.zero, PrefixPartial.pair _ _ => isFalse (fun h => nomatch h)
  | PrefixPartial.pair _ _, PrefixPartial.zero => isFalse (fun h => nomatch h)
  | PrefixPartial.pair u v, PrefixPartial.pair x y =>
    if hu : u = x then
      if hv : v = y then isTrue (by rw [hu, hv])
      else isFalse (fun h => hv (PrefixPartial.pair_inj h).2)
    else isFalse (fun h => hu (PrefixPartial.pair_inj h).1)

/-- **W4**: the word problem of the presentation is decidable: compare the normalized outputs
`evalRaw t`, `evalRaw u` (each `zero` or a unique pair of generator words). -/
instance decPresentedRel (t u : RawPrefixTerm b) : Decidable (PresentedRel t u) :=
  match decPP (evalRaw t) (evalRaw u) with
  | isTrue h => isTrue (completeness h)
  | isFalse h => isFalse (fun r => h (evalRaw_sound r))

/-- Decidable equality of presented classes. -/
instance decEqPresented : DecidableEq (PresentedPrefix b) := fun x y =>
  match decPP (evalPresented x) (evalPresented y) with
  | isTrue h => isTrue (evalPresented_injective h)
  | isFalse h => isFalse (fun e => h (congrArg evalPresented e))

/-- **W2/W3/W5**: the normalizer output is sound (the canonical expression is related to the input),
complete (related inputs have equal outputs and conversely) and agrees with the established model. -/
theorem word_problem (t u : RawPrefixTerm b) :
    PresentedRel t (canonTerm (evalRaw t)) ∧
    (PresentedRel t u ↔ evalRaw t = evalRaw u) ∧
    (PresentedRel t u ↔ canonTerm (evalRaw t) = canonTerm (evalRaw u)) ∧
    evalPresented (mk t) = evalRaw t :=
  ⟨normal_form_exists t, rel_iff_eval t u,
    ⟨fun h => by rw [evalRaw_sound h], fun h => completeness (canonTerm_injective h)⟩, rfl⟩

/-! ## §14. Universal property -/

section Universal

variable {M : Type} {N : PrefixPartial.MonoidZeroData M} (G : PrefixPartial.PolyGens M N b)

/-- Evaluation of raw expressions in a monoid with zero with polycyclic generators. -/
def rawEval : RawPrefixTerm b → M
  | RawPrefixTerm.zero => N.zero
  | RawPrefixTerm.one => N.mon.unit
  | RawPrefixTerm.fwd c => G.s c
  | RawPrefixTerm.bwd c => G.r c
  | RawPrefixTerm.mul t u => N.mon.op (rawEval t) (rawEval u)

theorem rawEval_step {t u : RawPrefixTerm b} (h : PresentedStep t u) : rawEval G t = rawEval G u := by
  cases h with
  | assoc x y z => exact N.mon.assoc _ _ _
  | one_left x => exact N.mon.unit_left _
  | one_right x => exact N.mon.unit_right _
  | zero_left x => exact N.zero_left _
  | zero_right x => exact N.zero_right _
  | match_gen c => exact G.rs_self c
  | distinct_gen c d h => exact G.rs_ne c d h

/-- **U1**: the evaluation respects the generated congruence. -/
theorem rawEval_rel {t u : RawPrefixTerm b} (h : PresentedRel t u) : rawEval G t = rawEval G u := by
  induction h with
  | step h => exact rawEval_step G h
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul_left u _ ih => exact congrArg (fun a => N.mon.op a (rawEval G u)) ih
  | mul_right t _ ih => exact congrArg (fun a => N.mon.op (rawEval G t) a) ih

/-- **The universal map** out of the presented algebra. -/
def presLift : PresentedPrefix b → M := Quotient.lift (rawEval G) (fun _ _ h => rawEval_rel G h)

/-- **U2–U5**. -/
theorem presLift_hom :
    presLift G zeroQ = N.zero ∧ presLift G oneQ = N.mon.unit ∧
    (∀ x y, presLift G (mulQ x y) = N.mon.op (presLift G x) (presLift G y)) ∧
    (∀ c, presLift G (fwdQ c) = G.s c) ∧ (∀ c, presLift G (bwdQ c) = G.r c) := by
  refine ⟨rfl, rfl, fun x y => ?_, fun _ => rfl, fun _ => rfl⟩
  induction x using ind
  induction y using ind
  rfl

/-- **U6**: uniqueness among homomorphisms with the prescribed generator values. -/
theorem presLift_unique (f : PresentedPrefix b → M) (hz : f zeroQ = N.zero) (h1 : f oneQ = N.mon.unit)
    (hm : ∀ x y, f (mulQ x y) = N.mon.op (f x) (f y)) (hs : ∀ c, f (fwdQ c) = G.s c)
    (hr : ∀ c, f (bwdQ c) = G.r c) (x : PresentedPrefix b) : f x = presLift G x := by
  induction x using ind with
  | h t =>
    induction t with
    | zero => exact hz
    | one => exact h1
    | fwd c => exact hs c
    | bwd c => exact hr c
    | mul t u iht ihu =>
      show f (mulQ (mk t) (mk u)) = N.mon.op (rawEval G t) (rawEval G u)
      rw [hm, iht, ihu]
      rfl

/-- The universal map factors through the isomorphism and the Task 26 evaluation `polyEval`. -/
theorem presLift_eq_polyEval (x : PresentedPrefix b) :
    presLift G x = PrefixPartial.polyEval G (evalPresented x) := by
  have H := PrefixPartial.polyEval_isHom G
  refine (presLift_unique G (fun y => PrefixPartial.polyEval G (evalPresented y)) H.1 H.2.1
    (fun y z => by
      show PrefixPartial.polyEval G (evalPresented (mulQ y z)) =
        N.mon.op (PrefixPartial.polyEval G (evalPresented y)) (PrefixPartial.polyEval G (evalPresented z))
      rw [evalPresented_mulQ, H.2.2]) (fun c => (PrefixPartial.polyEval_gens G c).1)
    (fun c => (PrefixPartial.polyEval_gens G c).2) x).symm

end Universal

/-! ## §15. Nontriviality and arity cases -/

/-- **`one ≠ zero` for every `b`** (including `b = 0`). -/
theorem oneQ_ne_zeroQ : (oneQ : PresentedPrefix b) ≠ zeroQ := fun h =>
  PrefixPartial.one_ne_zero (congrArg evalPresented h)

/-- **`b = 0`**, inside the presentation: every raw expression is equivalent to `zero` or `one`. -/
theorem raw_cases_zero : (t : RawPrefixTerm TreeN.zero) → PresentedRel t RawPrefixTerm.zero ∨ PresentedRel t RawPrefixTerm.one
  | RawPrefixTerm.zero => Or.inl (PresentedRel.refl _)
  | RawPrefixTerm.one => Or.inr (PresentedRel.refl _)
  | RawPrefixTerm.fwd c => absurd c.lt (Child.zero_empty c).elim
  | RawPrefixTerm.bwd c => absurd c.lt (Child.zero_empty c).elim
  | RawPrefixTerm.mul t u => by
    cases raw_cases_zero t with
    | inl ht => exact Or.inl (PresentedRel.trans (PresentedRel.mul_left u ht) (PresentedRel.zero_left' u))
    | inr ht =>
      cases raw_cases_zero u with
      | inl hu => exact Or.inl (PresentedRel.trans (PresentedRel.mul_right t hu) (PresentedRel.zero_right' t))
      | inr hu => exact Or.inr (PresentedRel.trans (PresentedRel.mul_left u ht)
          (PresentedRel.trans (PresentedRel.one_left' u) hu))

/-- **`b = 0`**: the presented algebra has exactly the two distinct elements `zero` and `one`. -/
theorem arity_zero_two_elements :
    (∀ x : PresentedPrefix TreeN.zero, x = zeroQ ∨ x = oneQ) ∧ (oneQ : PresentedPrefix TreeN.zero) ≠ zeroQ := by
  refine ⟨fun x => ?_, oneQ_ne_zeroQ⟩
  induction x using ind with
  | h t =>
    cases raw_cases_zero t with
    | inl h => exact Or.inl (mk_sound h)
    | inr h => exact Or.inr (mk_sound h)

theorem ne_zeroQ_iff (x : PresentedPrefix b) : x ≠ zeroQ ↔ evalPresented x ≠ PrefixPartial.zero :=
  ⟨fun h e => h (evalPresented_injective e), fun h e => h (by rw [e]; rfl)⟩

/-- **`b = 1`**: a product of nonzero presented elements is nonzero. -/
theorem unary_mulQ_ne_zero {x y : PresentedPrefix TreeN.one} (hx : x ≠ zeroQ) (hy : y ≠ zeroQ) :
    mulQ x y ≠ zeroQ := by
  rw [ne_zeroQ_iff, evalPresented_mulQ]
  exact PrefixPartial.unary_mul_ne_zero ((ne_zeroQ_iff x).mp hx) ((ne_zeroQ_iff y).mp hy)

/-- **`b = 1`**: forward words commute. -/
theorem unary_fwd_comm (u v : Word (Child TreeN.one)) :
    mulQ (fwdWordQ u) (fwdWordQ v) = mulQ (fwdWordQ v) (fwdWordQ u) :=
  evalPresented_injective (by
    rw [evalPresented_mulQ, evalPresented_mulQ]
    show PrefixPartial.mulP (evalRaw (fwdWord u)) (evalRaw (fwdWord v)) =
      PrefixPartial.mulP (evalRaw (fwdWord v)) (evalRaw (fwdWord u))
    rw [evalRaw_fwdWord, evalRaw_fwdWord]
    exact PrefixPartial.unary_fwd_comm u v)

/-- **Forward versus backward** (every `b` with a child, in particular `b = 1`): `R_c S_c = 1`, while
`S_c R_c` is a nonzero element different from `1`. -/
theorem fwd_bwd_asymmetry (c : Child b) :
    mulQ (bwdQ c) (fwdQ c) = oneQ ∧ mulQ (fwdQ c) (bwdQ c) ≠ oneQ ∧ mulQ (fwdQ c) (bwdQ c) ≠ zeroQ := by
  refine ⟨bwdQ_fwdQ c, fun h => ?_, fun h => ?_⟩
  · have e := congrArg evalPresented h
    rw [evalPresented_mulQ] at e
    exact (PrefixPartial.fwd_bwd_noncomm c).2.2 ((PrefixPartial.fwd_bwd_noncomm c).2.1.symm.trans e)
  · have e := congrArg evalPresented h
    rw [evalPresented_mulQ] at e
    exact PrefixPartial.pair_ne_zero _ _ ((PrefixPartial.fwd_bwd_noncomm c).2.1.symm.trans e)

/-- **`b ≥ 2`**: distinct generators give nonzero elements with zero product `R_c S_d`, whereas the
reversed product `S_d R_c` is nonzero. -/
theorem distinct_generators {c d : Child b} (h : c ≠ d) :
    mulQ (bwdQ c) (fwdQ d) = zeroQ ∧ bwdQ c ≠ zeroQ ∧ fwdQ d ≠ zeroQ ∧ mulQ (fwdQ d) (bwdQ c) ≠ zeroQ := by
  refine ⟨bwdQ_fwdQ_ne h, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact PrefixPartial.pair_ne_zero _ _ (congrArg evalPresented e)
  · exact PrefixPartial.pair_ne_zero _ _ (congrArg evalPresented e)
  · have e' := congrArg evalPresented e
    rw [evalPresented_mulQ] at e'
    exact PrefixPartial.pair_ne_zero [d] [c] ((PrefixPartial.mulP_eq_mid [d] [] [c]).symm.trans e')

/-! ## §21. Raw history versus quotient data -/

/-- **Noninjectivity of the quotient map**: the distinct raw histories `R_c S_c` and `one` represent
the same presented element. -/
theorem history_collapse (c : Child b) :
    mul (bwd c) (fwd c) ≠ RawPrefixTerm.one ∧ mk (mul (bwd c) (fwd c)) = (oneQ : PresentedPrefix b) :=
  ⟨bwd_fwd_ne_one c, bwdQ_fwdQ c⟩

/-- **Bracketing is forgotten** (every `b`, including `b = 0`). -/
theorem bracketing_collapse (x y z : RawPrefixTerm b) :
    mul (mul x y) z ≠ mul x (mul y z) ∧ mk (mul (mul x y) z) = mk (mul x (mul y z)) :=
  ⟨bracketing_distinct x y z, mk_sound (PresentedRel.assoc' x y z)⟩

/-- The raw expression of an unbracketed Task 26 generator history. -/
def histTerm : Word (PrefixPartial.GenSym b) → RawPrefixTerm b
  | [] => RawPrefixTerm.one
  | PrefixPartial.GenSym.fwd c :: l => mul (fwd c) (histTerm l)
  | PrefixPartial.GenSym.bwd c :: l => mul (bwd c) (histTerm l)

/-- Raw expressions refine the Task 26 histories: evaluation agrees with `evalSym`. -/
theorem evalRaw_histTerm : (l : Word (PrefixPartial.GenSym b)) → evalRaw (histTerm l) = PrefixPartial.evalSym l
  | [] => rfl
  | PrefixPartial.GenSym.fwd c :: l => by
    show PrefixPartial.mulP _ (evalRaw (histTerm l)) = PrefixPartial.mulP _ (PrefixPartial.evalSym l)
    rw [evalRaw_histTerm l]
    rfl
  | PrefixPartial.GenSym.bwd c :: l => by
    show PrefixPartial.mulP _ (evalRaw (histTerm l)) = PrefixPartial.mulP _ (PrefixPartial.evalSym l)
    rw [evalRaw_histTerm l]
    rfl

end PresentedPrefix

end LocalStar

end
