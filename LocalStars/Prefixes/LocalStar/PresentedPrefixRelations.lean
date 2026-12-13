module

public import LocalStar.PresentedPrefixSyntax

@[expose] public section

/-!
# Task 28 — defining relations, the generated congruence and the presented quotient

Source dependencies: only the independent raw syntax `LocalStar.PresentedPrefixSyntax` (hence only
the generator alphabet `Child b`).  No `PrefixPartial`, no word-pair carrier, no scalar.

* `PresentedStep`: the seven elementary defining relations (associativity, left/right identity,
  left/right zero, matching generators `R_c S_c ~ 1`, distinct generators `R_c S_d ~ 0`).  The
  relation `S_c R_c ~ 1` is **not** imposed.
* `PresentedRel`: the explicitly generated relation (steps, reflexivity, symmetry, transitivity,
  compatibility with the formal product in each argument).  It is a congruence
  (`presentedRel_congr`) and the **least** congruence containing the steps (`presentedRel_least`).
  It is defined before, and independently of, any semantic evaluation.
* `PresentedPrefix b := Quotient (presSetoid b)` with `zeroQ`, `oneQ`, `fwdQ`, `bwdQ`, `mulQ`,
  `invQ` defined through `Quotient.lift` / `Quotient.lift₂` (no choice of representatives) and the
  laws Q1–Q7.
-/

namespace LocalStar

namespace RawPrefixTerm

variable {b : TreeN}

/-- **The elementary defining relations** of the presentation. -/
inductive PresentedStep : RawPrefixTerm b → RawPrefixTerm b → Prop
  | assoc (x y z : RawPrefixTerm b) : PresentedStep (mul (mul x y) z) (mul x (mul y z))
  | one_left (x : RawPrefixTerm b) : PresentedStep (mul one x) x
  | one_right (x : RawPrefixTerm b) : PresentedStep (mul x one) x
  | zero_left (x : RawPrefixTerm b) : PresentedStep (mul zero x) zero
  | zero_right (x : RawPrefixTerm b) : PresentedStep (mul x zero) zero
  | match_gen (c : Child b) : PresentedStep (mul (bwd c) (fwd c)) one
  | distinct_gen (c d : Child b) (h : c ≠ d) : PresentedStep (mul (bwd c) (fwd d)) zero

/-- **The explicitly generated presentation relation**. -/
inductive PresentedRel : RawPrefixTerm b → RawPrefixTerm b → Prop
  | step {t u : RawPrefixTerm b} : PresentedStep t u → PresentedRel t u
  | refl (t : RawPrefixTerm b) : PresentedRel t t
  | symm {t u : RawPrefixTerm b} : PresentedRel t u → PresentedRel u t
  | trans {t u v : RawPrefixTerm b} : PresentedRel t u → PresentedRel u v → PresentedRel t v
  | mul_left {t t' : RawPrefixTerm b} (u : RawPrefixTerm b) : PresentedRel t t' →
      PresentedRel (mul t u) (mul t' u)
  | mul_right (t : RawPrefixTerm b) {u u' : RawPrefixTerm b} : PresentedRel u u' →
      PresentedRel (mul t u) (mul t u')

namespace PresentedRel

/-- **Congruence**: the formal product respects the relation in both arguments simultaneously. -/
theorem congr {t t' u u' : RawPrefixTerm b} (h1 : PresentedRel t t') (h2 : PresentedRel u u') :
    PresentedRel (mul t u) (mul t' u') :=
  trans (mul_left u h1) (mul_right t' h2)

theorem assoc' (x y z : RawPrefixTerm b) : PresentedRel (mul (mul x y) z) (mul x (mul y z)) :=
  step (PresentedStep.assoc x y z)

theorem one_left' (x : RawPrefixTerm b) : PresentedRel (mul one x) x := step (PresentedStep.one_left x)

theorem one_right' (x : RawPrefixTerm b) : PresentedRel (mul x one) x := step (PresentedStep.one_right x)

theorem zero_left' (x : RawPrefixTerm b) : PresentedRel (mul zero x) zero :=
  step (PresentedStep.zero_left x)

theorem zero_right' (x : RawPrefixTerm b) : PresentedRel (mul x zero) zero :=
  step (PresentedStep.zero_right x)

theorem match_gen' (c : Child b) : PresentedRel (mul (bwd c) (fwd c)) one :=
  step (PresentedStep.match_gen c)

theorem distinct_gen' {c d : Child b} (h : c ≠ d) : PresentedRel (mul (bwd c) (fwd d)) zero :=
  step (PresentedStep.distinct_gen c d h)

end PresentedRel

/-- `PresentedRel` is a multiplicative congruence: an equivalence relation compatible with the
formal product. -/
theorem presentedRel_congr :
    (∀ t : RawPrefixTerm b, PresentedRel t t) ∧
    (∀ t u : RawPrefixTerm b, PresentedRel t u → PresentedRel u t) ∧
    (∀ t u v : RawPrefixTerm b, PresentedRel t u → PresentedRel u v → PresentedRel t v) ∧
    (∀ t t' u u' : RawPrefixTerm b, PresentedRel t t' → PresentedRel u u' →
      PresentedRel (mul t u) (mul t' u')) :=
  ⟨PresentedRel.refl, fun _ _ => PresentedRel.symm, fun _ _ _ => PresentedRel.trans,
    fun _ _ _ _ => PresentedRel.congr⟩

/-- **Minimality**: `PresentedRel` is contained in every congruence containing the elementary
relations (it is the congruence *generated* by them). -/
theorem presentedRel_least (R : RawPrefixTerm b → RawPrefixTerm b → Prop)
    (hs : ∀ t u, PresentedStep t u → R t u) (hr : ∀ t, R t t) (hy : ∀ t u, R t u → R u t)
    (ht : ∀ t u v, R t u → R u v → R t v)
    (hl : ∀ t t' u, R t t' → R (mul t u) (mul t' u)) (hrr : ∀ t u u', R u u' → R (mul t u) (mul t u'))
    {t u : RawPrefixTerm b} (h : PresentedRel t u) : R t u := by
  induction h with
  | step h => exact hs _ _ h
  | refl t => exact hr t
  | symm _ ih => exact hy _ _ ih
  | trans _ _ ih1 ih2 => exact ht _ _ _ ih1 ih2
  | mul_left u _ ih => exact hl _ _ u ih
  | mul_right t _ ih => exact hrr t _ _ ih

/-! ## Relations derived inside the presentation -/

/-- The formal inverse respects the elementary relations. -/
theorem invRaw_step {t u : RawPrefixTerm b} (h : PresentedStep t u) : PresentedRel (invRaw t) (invRaw u) := by
  cases h with
  | assoc x y z => exact PresentedRel.symm (PresentedRel.assoc' _ _ _)
  | one_left x => exact PresentedRel.one_right' _
  | one_right x => exact PresentedRel.one_left' _
  | zero_left x => exact PresentedRel.zero_right' _
  | zero_right x => exact PresentedRel.zero_left' _
  | match_gen c => exact PresentedRel.match_gen' c
  | distinct_gen c d h => exact PresentedRel.distinct_gen' (fun e => h e.symm)

/-- The formal inverse respects the generated congruence. -/
theorem invRaw_rel {t u : RawPrefixTerm b} (h : PresentedRel t u) : PresentedRel (invRaw t) (invRaw u) := by
  induction h with
  | step h => exact invRaw_step h
  | refl t => exact PresentedRel.refl _
  | symm _ ih => exact PresentedRel.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRel.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRel.mul_right _ ih
  | mul_right t _ ih => exact PresentedRel.mul_left _ ih

/-- Letter renaming along an injective map respects the elementary relations. -/
theorem mapRaw_step {b' : TreeN} (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y)
    {t u : RawPrefixTerm b} (h : PresentedStep t u) : PresentedRel (mapRaw σ t) (mapRaw σ u) := by
  cases h with
  | assoc x y z => exact PresentedRel.assoc' _ _ _
  | one_left x => exact PresentedRel.one_left' _
  | one_right x => exact PresentedRel.one_right' _
  | zero_left x => exact PresentedRel.zero_left' _
  | zero_right x => exact PresentedRel.zero_right' _
  | match_gen c => exact PresentedRel.match_gen' (σ c)
  | distinct_gen c d h => exact PresentedRel.distinct_gen' (fun e => h (hσ c d e))

theorem mapRaw_rel {b' : TreeN} (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y)
    {t u : RawPrefixTerm b} (h : PresentedRel t u) : PresentedRel (mapRaw σ t) (mapRaw σ u) := by
  induction h with
  | step h => exact mapRaw_step σ hσ h
  | refl t => exact PresentedRel.refl _
  | symm _ ih => exact PresentedRel.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRel.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRel.mul_left _ ih
  | mul_right t _ ih => exact PresentedRel.mul_right _ ih

end RawPrefixTerm

open RawPrefixTerm

/-- The setoid of raw expressions modulo the generated congruence. -/
def presSetoid (b : TreeN) : Setoid (RawPrefixTerm b) :=
  ⟨PresentedRel, ⟨PresentedRel.refl, PresentedRel.symm, PresentedRel.trans⟩⟩

/-- **The presented algebra**: raw expressions modulo `PresentedRel`. -/
def PresentedPrefix (b : TreeN) : Type := Quotient (presSetoid b)

namespace PresentedPrefix

variable {b : TreeN}

/-- The class of a raw expression. -/
def mk (t : RawPrefixTerm b) : PresentedPrefix b := Quotient.mk (presSetoid b) t

/-- **Q6**: two representatives give the same class iff they are presentation-equivalent. -/
theorem mk_eq_iff (t u : RawPrefixTerm b) : mk t = mk u ↔ PresentedRel t u :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_sound {t u : RawPrefixTerm b} (h : PresentedRel t u) : mk t = mk u := Quotient.sound h

theorem ind {motive : PresentedPrefix b → Prop} (h : ∀ t, motive (mk t)) (x : PresentedPrefix b) :
    motive x :=
  Quotient.ind h x

theorem mk_surjective (x : PresentedPrefix b) : ∃ t, mk t = x := by
  induction x using ind
  exact ⟨_, rfl⟩

def zeroQ : PresentedPrefix b := mk zero
def oneQ : PresentedPrefix b := mk one
def fwdQ (c : Child b) : PresentedPrefix b := mk (fwd c)
def bwdQ (c : Child b) : PresentedPrefix b := mk (bwd c)

/-- **Q1**: the multiplication, descended through the quotient in both arguments. -/
def mulQ : PresentedPrefix b → PresentedPrefix b → PresentedPrefix b :=
  Quotient.lift₂ (fun t u => mk (mul t u)) (fun _ _ _ _ h1 h2 => Quotient.sound (PresentedRel.congr h1 h2))

theorem mulQ_mk (t u : RawPrefixTerm b) : mulQ (mk t) (mk u) = mk (mul t u) := rfl

/-- The inverse operation, descended from the formal inverse. -/
def invQ : PresentedPrefix b → PresentedPrefix b :=
  Quotient.lift (fun t => mk (invRaw t)) (fun _ _ h => Quotient.sound (invRaw_rel h))

theorem invQ_mk (t : RawPrefixTerm b) : invQ (mk t) = mk (invRaw t) := rfl

/-- **Q2**: associativity. -/
theorem mulQ_assoc (x y z : PresentedPrefix b) : mulQ (mulQ x y) z = mulQ x (mulQ y z) :=
  by
    induction x using ind
    induction y using ind
    induction z using ind
    exact mk_sound (PresentedRel.assoc' _ _ _)

/-- **Q3** (left). -/
theorem oneQ_mulQ (x : PresentedPrefix b) : mulQ oneQ x = x :=
  by
    induction x using ind
    exact mk_sound (PresentedRel.one_left' _)

/-- **Q3** (right). -/
theorem mulQ_oneQ (x : PresentedPrefix b) : mulQ x oneQ = x :=
  by
    induction x using ind
    exact mk_sound (PresentedRel.one_right' _)

/-- **Q4** (left). -/
theorem zeroQ_mulQ (x : PresentedPrefix b) : mulQ zeroQ x = zeroQ :=
  by
    induction x using ind
    exact mk_sound (PresentedRel.zero_left' _)

/-- **Q4** (right). -/
theorem mulQ_zeroQ (x : PresentedPrefix b) : mulQ x zeroQ = zeroQ :=
  by
    induction x using ind
    exact mk_sound (PresentedRel.zero_right' _)

/-- **Q5**: the matching generator relation holds in the quotient. -/
theorem bwdQ_fwdQ (c : Child b) : mulQ (bwdQ c) (fwdQ c) = oneQ := mk_sound (PresentedRel.match_gen' c)

/-- **Q5**: the distinct generator relation holds in the quotient. -/
theorem bwdQ_fwdQ_ne {c d : Child b} (h : c ≠ d) : mulQ (bwdQ c) (fwdQ d) = zeroQ :=
  mk_sound (PresentedRel.distinct_gen' h)

/-- **Q7**: summary — a monoid with absorbing zero satisfying the polycyclic relations. -/
theorem monoid_with_zero :
    (∀ x y z : PresentedPrefix b, mulQ (mulQ x y) z = mulQ x (mulQ y z)) ∧
    (∀ x : PresentedPrefix b, mulQ oneQ x = x ∧ mulQ x oneQ = x) ∧
    (∀ x : PresentedPrefix b, mulQ zeroQ x = zeroQ ∧ mulQ x zeroQ = zeroQ) ∧
    (∀ c : Child b, mulQ (bwdQ c) (fwdQ c) = oneQ) ∧
    (∀ c d : Child b, c ≠ d → mulQ (bwdQ c) (fwdQ d) = zeroQ) :=
  ⟨mulQ_assoc, fun x => ⟨oneQ_mulQ x, mulQ_oneQ x⟩, fun x => ⟨zeroQ_mulQ x, mulQ_zeroQ x⟩,
    bwdQ_fwdQ, fun _ _ h => bwdQ_fwdQ_ne h⟩

/-! ## The inverse operation -/

theorem invQ_invQ (x : PresentedPrefix b) : invQ (invQ x) = x :=
  by
    induction x using ind
    exact congrArg mk (invRaw_invRaw _)

theorem invQ_mulQ (x y : PresentedPrefix b) : invQ (mulQ x y) = mulQ (invQ y) (invQ x) :=
  by
    induction x using ind
    induction y using ind
    rfl

theorem invQ_fwdQ (c : Child b) : invQ (fwdQ c) = bwdQ c := rfl
theorem invQ_bwdQ (c : Child b) : invQ (bwdQ c) = fwdQ c := rfl
theorem invQ_zeroQ : invQ (zeroQ : PresentedPrefix b) = zeroQ := rfl
theorem invQ_oneQ : invQ (oneQ : PresentedPrefix b) = oneQ := rfl

/-! ## Words of generators -/

/-- The class of the forward word expression. -/
def fwdWordQ (u : Word (Child b)) : PresentedPrefix b := mk (fwdWord u)

/-- The class of the backward word expression. -/
def bwdWordQ (v : Word (Child b)) : PresentedPrefix b := mk (bwdWord v)

/-- The class of the normal-form expression `S(u) R(v)`. -/
def nfQ (u v : Word (Child b)) : PresentedPrefix b := mk (nfTerm u v)

theorem nfQ_eq (u v : Word (Child b)) : nfQ u v = mulQ (fwdWordQ u) (bwdWordQ v) := rfl

theorem fwdWordQ_cons (c : Child b) (u : Word (Child b)) :
    fwdWordQ (c :: u) = mulQ (fwdQ c) (fwdWordQ u) := rfl

theorem bwdWordQ_cons (c : Child b) (v : Word (Child b)) :
    bwdWordQ (c :: v) = mulQ (bwdWordQ v) (bwdQ c) := rfl

/-- **The prefix-cancellation relation, derived inside the presentation**: `R(c :: v) S(c :: x) =
R(v) S(x)`. -/
theorem bwd_fwd_cancel (c : Child b) (v x : Word (Child b)) :
    mulQ (bwdWordQ (c :: v)) (fwdWordQ (c :: x)) = mulQ (bwdWordQ v) (fwdWordQ x) := by
  rw [bwdWordQ_cons, fwdWordQ_cons, mulQ_assoc, ← mulQ_assoc (bwdQ c), bwdQ_fwdQ, oneQ_mulQ]

/-- **Prefix incompatibility, derived inside the presentation**: `R(c :: v) S(d :: x) = 0` for
`c ≠ d`. -/
theorem bwd_fwd_clash {c d : Child b} (h : c ≠ d) (v x : Word (Child b)) :
    mulQ (bwdWordQ (c :: v)) (fwdWordQ (d :: x)) = zeroQ := by
  rw [bwdWordQ_cons, fwdWordQ_cons, mulQ_assoc, ← mulQ_assoc (bwdQ c), bwdQ_fwdQ_ne h, zeroQ_mulQ,
    mulQ_zeroQ]

end PresentedPrefix

end LocalStar

end
