module

public import LocalStar.GenericPrefixSyntax
public import LocalStar.WordStructure

@[expose] public section

/-!
# Task 29 — the generic presentation `PresentedOn α`

Source dependencies: the generic raw syntax (`LocalStar.GenericPrefixSyntax`) and the generic word
algebra `LocalStar.WordStructure` (only for the monoid interface `WordAlg.MonoidData` and list
lemmas on `Word α`).  The generator alphabet `α` is arbitrary; **no** decidable equality, no
finiteness, no `TreeN`-valued branching parameter, no `Child b`, no `PrefixPartial`, no scalar.

* `PresentedStepOn`: the seven elementary defining relations.  The distinct-generator relation
  carries an explicit proof `x ≠ y`; the relation `S_x R_x ~ 1` is **not** imposed.
* `PresentedRelOn`: the explicitly generated relation; it is a congruence (`presentedRelOn_congr`)
  and the least congruence containing the steps (`presentedRelOn_least`).  It is defined by
  generation, before any model.
* `PresentedOn α := Quotient (presSetoidOn α)` with operations through `Quotient.lift` /
  `Quotient.lift₂` and the laws P1–P5.
* **P7** universal property (`liftOn`, `liftOn_unique`) for an arbitrary monoid with absorbing
  zero carrying generators `s x`, `r x` with `r x s x = 1`, `r x s y = 0` (`x ≠ y`).
* **The relational model** `relEvalOn`: every raw expression denotes a relation on `Word α`
  (forward generator = head extension `w ↦ x :: w`, backward generator = its converse, product =
  relational composition).  It needs **no** decidable equality on `α` (only `propext` and
  function extensionality, i.e. `Quot.sound`).  It gives **P6** nontriviality (`zeroOn_ne_oneOn`)
  and **N2** uniqueness of nonzero normal forms (`nfOn_injective`, `nfOn_ne_zeroOn`) for an
  arbitrary alphabet.
-/

open ListOps

namespace LocalStar

namespace RawTermOn

variable {α β : Type}

/-- **The elementary defining relations** of the generic presentation. -/
inductive PresentedStepOn : RawTermOn α → RawTermOn α → Prop
  | assoc (x y z : RawTermOn α) : PresentedStepOn (mul (mul x y) z) (mul x (mul y z))
  | one_left (x : RawTermOn α) : PresentedStepOn (mul one x) x
  | one_right (x : RawTermOn α) : PresentedStepOn (mul x one) x
  | zero_left (x : RawTermOn α) : PresentedStepOn (mul zero x) zero
  | zero_right (x : RawTermOn α) : PresentedStepOn (mul x zero) zero
  | match_gen (x : α) : PresentedStepOn (mul (bwd x) (fwd x)) one
  | distinct_gen (x y : α) (h : x ≠ y) : PresentedStepOn (mul (bwd x) (fwd y)) zero

/-- **The explicitly generated generic presentation relation**. -/
inductive PresentedRelOn : RawTermOn α → RawTermOn α → Prop
  | step {t u : RawTermOn α} : PresentedStepOn t u → PresentedRelOn t u
  | refl (t : RawTermOn α) : PresentedRelOn t t
  | symm {t u : RawTermOn α} : PresentedRelOn t u → PresentedRelOn u t
  | trans {t u v : RawTermOn α} : PresentedRelOn t u → PresentedRelOn u v → PresentedRelOn t v
  | mul_left {t t' : RawTermOn α} (u : RawTermOn α) : PresentedRelOn t t' →
      PresentedRelOn (mul t u) (mul t' u)
  | mul_right (t : RawTermOn α) {u u' : RawTermOn α} : PresentedRelOn u u' →
      PresentedRelOn (mul t u) (mul t u')

namespace PresentedRelOn

theorem congr {t t' u u' : RawTermOn α} (h1 : PresentedRelOn t t') (h2 : PresentedRelOn u u') :
    PresentedRelOn (mul t u) (mul t' u') :=
  trans (mul_left u h1) (mul_right t' h2)

end PresentedRelOn

/-- `PresentedRelOn` is a multiplicative congruence. -/
theorem presentedRelOn_congr :
    (∀ t : RawTermOn α, PresentedRelOn t t) ∧
    (∀ t u : RawTermOn α, PresentedRelOn t u → PresentedRelOn u t) ∧
    (∀ t u v : RawTermOn α, PresentedRelOn t u → PresentedRelOn u v → PresentedRelOn t v) ∧
    (∀ t t' u u' : RawTermOn α, PresentedRelOn t t' → PresentedRelOn u u' →
      PresentedRelOn (mul t u) (mul t' u')) :=
  ⟨PresentedRelOn.refl, fun _ _ => PresentedRelOn.symm, fun _ _ _ => PresentedRelOn.trans,
    fun _ _ _ _ => PresentedRelOn.congr⟩

/-- **Minimality**: `PresentedRelOn` is the least congruence containing the elementary relations. -/
theorem presentedRelOn_least (R : RawTermOn α → RawTermOn α → Prop)
    (hs : ∀ t u, PresentedStepOn t u → R t u) (hr : ∀ t, R t t) (hy : ∀ t u, R t u → R u t)
    (ht : ∀ t u v, R t u → R u v → R t v)
    (hl : ∀ t t' u, R t t' → R (mul t u) (mul t' u))
    (hrr : ∀ t u u', R u u' → R (mul t u) (mul t u'))
    {t u : RawTermOn α} (h : PresentedRelOn t u) : R t u := by
  induction h with
  | step h => exact hs _ _ h
  | refl t => exact hr t
  | symm _ ih => exact hy _ _ ih
  | trans _ _ ih1 ih2 => exact ht _ _ _ ih1 ih2
  | mul_left u _ ih => exact hl _ _ u ih
  | mul_right t _ ih => exact hrr t _ _ ih

/-- The formal inverse respects the generated congruence. -/
theorem invRawOn_rel {t u : RawTermOn α} (h : PresentedRelOn t u) :
    PresentedRelOn (invRawOn t) (invRawOn u) := by
  induction h with
  | step h =>
    cases h with
    | assoc x y z => exact PresentedRelOn.symm (PresentedRelOn.step (PresentedStepOn.assoc _ _ _))
    | one_left x => exact PresentedRelOn.step (PresentedStepOn.one_right _)
    | one_right x => exact PresentedRelOn.step (PresentedStepOn.one_left _)
    | zero_left x => exact PresentedRelOn.step (PresentedStepOn.zero_right _)
    | zero_right x => exact PresentedRelOn.step (PresentedStepOn.zero_left _)
    | match_gen x => exact PresentedRelOn.step (PresentedStepOn.match_gen x)
    | distinct_gen x y h =>
      exact PresentedRelOn.step (PresentedStepOn.distinct_gen y x (fun e => h e.symm))
  | refl t => exact PresentedRelOn.refl _
  | symm _ ih => exact PresentedRelOn.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRelOn.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRelOn.mul_right _ ih
  | mul_right t _ ih => exact PresentedRelOn.mul_left _ ih

/-- Letter renaming along an **injective** map respects the generated congruence. -/
theorem mapRawOn_rel (σ : α → β) (hσ : ∀ x y, σ x = σ y → x = y)
    {t u : RawTermOn α} (h : PresentedRelOn t u) : PresentedRelOn (mapRawOn σ t) (mapRawOn σ u) := by
  induction h with
  | step h =>
    cases h with
    | assoc x y z => exact PresentedRelOn.step (PresentedStepOn.assoc _ _ _)
    | one_left x => exact PresentedRelOn.step (PresentedStepOn.one_left _)
    | one_right x => exact PresentedRelOn.step (PresentedStepOn.one_right _)
    | zero_left x => exact PresentedRelOn.step (PresentedStepOn.zero_left _)
    | zero_right x => exact PresentedRelOn.step (PresentedStepOn.zero_right _)
    | match_gen x => exact PresentedRelOn.step (PresentedStepOn.match_gen (σ x))
    | distinct_gen x y h =>
      exact PresentedRelOn.step (PresentedStepOn.distinct_gen _ _ (fun e => h (hσ x y e)))
  | refl t => exact PresentedRelOn.refl _
  | symm _ ih => exact PresentedRelOn.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRelOn.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRelOn.mul_left _ ih
  | mul_right t _ ih => exact PresentedRelOn.mul_right _ ih

/-! ## The relational model (no decidability of `α` required) -/

/-- Binary relations on words (`a ↦ c`). -/
abbrev WordRelOn (α : Type) : Type := Word α → Word α → Prop

/-- **Relational evaluation**: `fwd x` is head extension `a ↦ x :: a`, `bwd x` its converse,
`mul t u` is "first `u`, then `t`" (relational composition). -/
def relEvalOn : RawTermOn α → WordRelOn α
  | zero => fun _ _ => False
  | one => fun a c => a = c
  | fwd x => fun a c => c = x :: a
  | bwd x => fun a c => a = x :: c
  | mul t u => fun a c => ∃ m, relEvalOn u a m ∧ relEvalOn t m c

theorem wordRel_ext {R S : WordRelOn α} (h : ∀ a c, R a c ↔ S a c) : R = S :=
  funext fun a => funext fun c => propext (h a c)

/-- Soundness of every elementary relation in the relational model. -/
theorem relEvalOn_step {t u : RawTermOn α} (h : PresentedStepOn t u) : relEvalOn t = relEvalOn u := by
  cases h with
  | assoc x y z =>
    exact wordRel_ext fun a c =>
      ⟨fun ⟨m, hz, n, hy, hx⟩ => ⟨n, ⟨m, hz, hy⟩, hx⟩, fun ⟨n, ⟨m, hz, hy⟩, hx⟩ => ⟨m, hz, n, hy, hx⟩⟩
  | one_left x =>
    exact wordRel_ext fun a c => ⟨fun ⟨m, hx, e⟩ => e ▸ hx, fun hx => ⟨c, hx, rfl⟩⟩
  | one_right x =>
    exact wordRel_ext fun a c => ⟨fun ⟨m, e, hx⟩ => e ▸ hx, fun hx => ⟨a, rfl, hx⟩⟩
  | zero_left x => exact wordRel_ext fun a c => ⟨fun ⟨_, _, f⟩ => f, fun f => f.elim⟩
  | zero_right x => exact wordRel_ext fun a c => ⟨fun ⟨_, f, _⟩ => f, fun f => f.elim⟩
  | match_gen x =>
    exact wordRel_ext fun a c =>
      ⟨fun ⟨m, h1, h2⟩ => by
        have e : x :: a = x :: c := h1.symm.trans h2
        injection e, fun e => ⟨x :: a, rfl, show x :: a = x :: c from congrArg (List.cons x) e⟩⟩
  | distinct_gen x y hne =>
    exact wordRel_ext fun a c =>
      ⟨fun ⟨m, h1, h2⟩ => by
        have e : y :: a = x :: c := h1.symm.trans h2
        injection e with e1 _
        exact hne e1.symm, fun f => f.elim⟩

/-- **Soundness** of the generated congruence in the relational model. -/
theorem relEvalOn_sound {t u : RawTermOn α} (h : PresentedRelOn t u) : relEvalOn t = relEvalOn u := by
  induction h with
  | step h => exact relEvalOn_step h
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul_left u _ ih => show (fun a c => ∃ m, _ ∧ _) = (fun a c => ∃ m, _ ∧ _); rw [ih]
  | mul_right t _ ih => show (fun a c => ∃ m, _ ∧ _) = (fun a c => ∃ m, _ ∧ _); rw [ih]

theorem relEvalOn_fwdWordOn : (u : Word α) → ∀ a c, relEvalOn (fwdWordOn u) a c ↔ c = appL u a
  | [], a, c => ⟨fun h => h.symm, fun h => h.symm⟩
  | x :: u, a, c => by
    constructor
    · intro ⟨m, hm, hc⟩
      rw [(relEvalOn_fwdWordOn u a m).mp hm] at hc
      exact hc
    · intro hc
      exact ⟨appL u a, (relEvalOn_fwdWordOn u a _).mpr rfl, hc⟩

theorem relEvalOn_bwdWordOn : (v : Word α) → ∀ a c, relEvalOn (bwdWordOn v) a c ↔ a = appL v c
  | [], a, c => Iff.rfl
  | x :: v, a, c => by
    constructor
    · intro ⟨m, hm, hc⟩
      rw [(relEvalOn_bwdWordOn v m c).mp hc] at hm
      exact hm
    · intro ha
      exact ⟨appL v c, ha, (relEvalOn_bwdWordOn v _ c).mpr rfl⟩

/-- The relation denoted by the normal form `S(u) R(v)`: `v ++ w ↦ u ++ w`. -/
theorem relEvalOn_nfTermOn (u v : Word α) (a c : Word α) :
    relEvalOn (nfTermOn u v) a c ↔ ∃ w, a = appL v w ∧ c = appL u w := by
  constructor
  · intro ⟨m, hm, hc⟩
    exact ⟨m, (relEvalOn_bwdWordOn v a m).mp hm, (relEvalOn_fwdWordOn u m c).mp hc⟩
  · intro ⟨w, ha, hc⟩
    exact ⟨w, (relEvalOn_bwdWordOn v a w).mpr ha, (relEvalOn_fwdWordOn u w c).mpr hc⟩

/-- The relational model separates distinct normal forms. -/
theorem relEvalOn_nf_injective {u v u' v' : Word α}
    (h : relEvalOn (nfTermOn u v) = relEvalOn (nfTermOn u' v')) : u = u' ∧ v = v' := by
  have h1 : relEvalOn (nfTermOn u' v') v u := by
    rw [← h]; exact (relEvalOn_nfTermOn u v v u).mpr ⟨[], (appL_nil v).symm, (appL_nil u).symm⟩
  have h2 : relEvalOn (nfTermOn u v) v' u' := by
    rw [h]; exact (relEvalOn_nfTermOn u' v' v' u').mpr ⟨[], (appL_nil v').symm, (appL_nil u').symm⟩
  obtain ⟨w, hv, hu⟩ := (relEvalOn_nfTermOn u' v' v u).mp h1
  obtain ⟨w', hv', hu'⟩ := (relEvalOn_nfTermOn u v v' u').mp h2
  have e : appL v (appL w' w) = v := by rw [← appL_assoc, ← hv', ← hv]
  have hn := WordAlg.appL_eq_nil_both (WordAlg.appL_eq_left_self_word e)
  rw [hn.2, appL_nil] at hv hu
  exact ⟨hu, hv⟩

end RawTermOn

open RawTermOn

/-- The setoid of generic raw expressions modulo the generated congruence. -/
def presSetoidOn (α : Type) : Setoid (RawTermOn α) :=
  ⟨PresentedRelOn, ⟨PresentedRelOn.refl, PresentedRelOn.symm, PresentedRelOn.trans⟩⟩

/-- **The generic presented algebra** `PresentedOn α`. -/
def PresentedOn (α : Type) : Type := Quotient (presSetoidOn α)

namespace PresentedOn

variable {α β : Type}

/-- The class of a raw expression. -/
def mk (t : RawTermOn α) : PresentedOn α := Quotient.mk (presSetoidOn α) t

theorem mk_eq_iff (t u : RawTermOn α) : mk t = mk u ↔ PresentedRelOn t u :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_sound {t u : RawTermOn α} (h : PresentedRelOn t u) : mk t = mk u := Quotient.sound h

theorem ind {motive : PresentedOn α → Prop} (h : ∀ t, motive (mk t)) (x : PresentedOn α) :
    motive x :=
  Quotient.ind h x

def zeroOn : PresentedOn α := mk RawTermOn.zero
def oneOn : PresentedOn α := mk RawTermOn.one
def fwdOn (x : α) : PresentedOn α := mk (RawTermOn.fwd x)
def bwdOn (x : α) : PresentedOn α := mk (RawTermOn.bwd x)

/-- **P1**: well-defined multiplication. -/
def mulOn : PresentedOn α → PresentedOn α → PresentedOn α :=
  Quotient.lift₂ (fun t u => mk (RawTermOn.mul t u))
    (fun _ _ _ _ h1 h2 => Quotient.sound (PresentedRelOn.congr h1 h2))

theorem mulOn_mk (t u : RawTermOn α) : mulOn (mk t) (mk u) = mk (RawTermOn.mul t u) := rfl

/-- The inverse operation, descended from the formal inverse. -/
def invOn : PresentedOn α → PresentedOn α :=
  Quotient.lift (fun t => mk (invRawOn t)) (fun _ _ h => Quotient.sound (invRawOn_rel h))

theorem invOn_mk (t : RawTermOn α) : invOn (mk t) = mk (invRawOn t) := rfl

/-- **P2**: associativity. -/
theorem mulOn_assoc (x y z : PresentedOn α) : mulOn (mulOn x y) z = mulOn x (mulOn y z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact mk_sound (PresentedRelOn.step (PresentedStepOn.assoc _ _ _))

/-- **P3** (left). -/
theorem oneOn_mulOn (x : PresentedOn α) : mulOn oneOn x = x := by
  induction x using ind
  exact mk_sound (PresentedRelOn.step (PresentedStepOn.one_left _))

/-- **P3** (right). -/
theorem mulOn_oneOn (x : PresentedOn α) : mulOn x oneOn = x := by
  induction x using ind
  exact mk_sound (PresentedRelOn.step (PresentedStepOn.one_right _))

/-- **P4** (left). -/
theorem zeroOn_mulOn (x : PresentedOn α) : mulOn zeroOn x = zeroOn := by
  induction x using ind
  exact mk_sound (PresentedRelOn.step (PresentedStepOn.zero_left _))

/-- **P4** (right). -/
theorem mulOn_zeroOn (x : PresentedOn α) : mulOn x zeroOn = zeroOn := by
  induction x using ind
  exact mk_sound (PresentedRelOn.step (PresentedStepOn.zero_right _))

/-- **P5**: the matching generator relation. -/
theorem bwdOn_fwdOn (x : α) : mulOn (bwdOn x) (fwdOn x) = oneOn :=
  mk_sound (PresentedRelOn.step (PresentedStepOn.match_gen x))

/-- **P5**: the distinct generator relation (explicit proof of distinctness). -/
theorem bwdOn_fwdOn_ne {x y : α} (h : x ≠ y) : mulOn (bwdOn x) (fwdOn y) = zeroOn :=
  mk_sound (PresentedRelOn.step (PresentedStepOn.distinct_gen x y h))

theorem invOn_invOn (x : PresentedOn α) : invOn (invOn x) = x := by
  induction x using ind
  exact congrArg mk (invRawOn_invRawOn _)

theorem invOn_mulOn (x y : PresentedOn α) : invOn (mulOn x y) = mulOn (invOn y) (invOn x) := by
  induction x using ind
  induction y using ind
  rfl

theorem invOn_fwdOn (x : α) : invOn (fwdOn x) = bwdOn x := rfl
theorem invOn_bwdOn (x : α) : invOn (bwdOn x) = fwdOn x := rfl
theorem invOn_oneOn : invOn (oneOn : PresentedOn α) = oneOn := rfl
theorem invOn_zeroOn : invOn (zeroOn : PresentedOn α) = zeroOn := rfl

/-- The monoid structure of the generic presented algebra. -/
def presMonoidOn (α : Type) : WordAlg.MonoidData (PresentedOn α) :=
  ⟨mulOn, oneOn, mulOn_assoc, oneOn_mulOn, mulOn_oneOn⟩

/-! ## Words of generators -/

def fwdWordQ (u : Word α) : PresentedOn α := mk (fwdWordOn u)
def bwdWordQ (v : Word α) : PresentedOn α := mk (bwdWordOn v)

/-- The class of the normal form `S(u) R(v)`. -/
def nfOn (u v : Word α) : PresentedOn α := mk (nfTermOn u v)

theorem nfOn_eq (u v : Word α) : nfOn u v = mulOn (fwdWordQ u) (bwdWordQ v) := rfl

theorem fwdWordQ_nil : fwdWordQ ([] : Word α) = oneOn := rfl
theorem bwdWordQ_nil : bwdWordQ ([] : Word α) = oneOn := rfl

theorem fwdWordQ_cons (x : α) (u : Word α) : fwdWordQ (x :: u) = mulOn (fwdOn x) (fwdWordQ u) := rfl

theorem bwdWordQ_cons (x : α) (v : Word α) : bwdWordQ (x :: v) = mulOn (bwdWordQ v) (bwdOn x) := rfl

theorem fwdWordQ_single (x : α) : fwdWordQ [x] = fwdOn x :=
  show mulOn (fwdOn x) oneOn = fwdOn x from mulOn_oneOn _

theorem fwdWordQ_appL (u v : Word α) :
    fwdWordQ (appL u v) = mulOn (fwdWordQ u) (fwdWordQ v) := by
  induction u with
  | nil => exact (oneOn_mulOn _).symm
  | cons x u ih =>
    show mulOn (fwdOn x) (fwdWordQ (appL u v)) = mulOn (mulOn (fwdOn x) (fwdWordQ u)) (fwdWordQ v)
    rw [ih, mulOn_assoc]

theorem bwdWordQ_appL (u v : Word α) :
    bwdWordQ (appL u v) = mulOn (bwdWordQ v) (bwdWordQ u) := by
  induction u with
  | nil => exact (mulOn_oneOn _).symm
  | cons x u ih =>
    show mulOn (bwdWordQ (appL u v)) (bwdOn x) = mulOn (bwdWordQ v) (mulOn (bwdWordQ u) (bwdOn x))
    rw [ih, mulOn_assoc]

theorem invOn_fwdWordQ (u : Word α) : invOn (fwdWordQ u) = bwdWordQ u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    show invOn (mulOn (fwdOn x) (fwdWordQ u)) = mulOn (bwdWordQ u) (bwdOn x)
    rw [invOn_mulOn, ih]
    rfl

/-- `R(v) S(v ++ x) = S(x)`: prefix cancellation inside the presentation. -/
theorem bwd_fwd_cancel_appL (v x : Word α) :
    mulOn (bwdWordQ v) (fwdWordQ (appL v x)) = fwdWordQ x := by
  induction v with
  | nil => exact oneOn_mulOn _
  | cons c v ih =>
    show mulOn (mulOn (bwdWordQ v) (bwdOn c)) (mulOn (fwdOn c) (fwdWordQ (appL v x))) = _
    rw [mulOn_assoc, ← mulOn_assoc (bwdOn c), bwdOn_fwdOn, oneOn_mulOn, ih]

/-- `R(v ++ z) S(v) = R(z)`. -/
theorem bwd_appL_fwd_cancel (v z : Word α) :
    mulOn (bwdWordQ (appL v z)) (fwdWordQ v) = bwdWordQ z := by
  have h := congrArg invOn (bwd_fwd_cancel_appL v z)
  rw [invOn_mulOn, invOn_fwdWordQ, invOn_fwdWordQ] at h
  have h2 : invOn (bwdWordQ v) = fwdWordQ v := by rw [← invOn_fwdWordQ, invOn_invOn]
  rw [h2] at h
  exact h

/-- `R(x :: v) S(y :: u) = 0` for `x ≠ y`: incompatible prefixes. -/
theorem bwd_fwd_clash {x y : α} (h : x ≠ y) (v u : Word α) :
    mulOn (bwdWordQ (x :: v)) (fwdWordQ (y :: u)) = zeroOn := by
  rw [bwdWordQ_cons, fwdWordQ_cons, mulOn_assoc, ← mulOn_assoc (bwdOn x), bwdOn_fwdOn_ne h,
    zeroOn_mulOn, mulOn_zeroOn]

/-- `R(x :: v) S(x :: u) = R(v) S(u)`. -/
theorem bwd_fwd_cons_cancel (x : α) (v u : Word α) :
    mulOn (bwdWordQ (x :: v)) (fwdWordQ (x :: u)) = mulOn (bwdWordQ v) (fwdWordQ u) := by
  rw [bwdWordQ_cons, fwdWordQ_cons, mulOn_assoc, ← mulOn_assoc (bwdOn x), bwdOn_fwdOn, oneOn_mulOn]

/-! ## The relational model on the quotient: P6 and N2 for an arbitrary alphabet -/

/-- The relation denoted by an element of the presented algebra. -/
def relOn : PresentedOn α → WordRelOn α :=
  Quotient.lift relEvalOn (fun _ _ h => relEvalOn_sound h)

theorem relOn_mk (t : RawTermOn α) : relOn (mk t) = relEvalOn t := rfl

/-- **P6**: nontriviality, `zero ≠ one`, for every alphabet. -/
theorem zeroOn_ne_oneOn : (zeroOn : PresentedOn α) ≠ oneOn := fun h => by
  have e : relOn (zeroOn : PresentedOn α) [] [] = relOn (oneOn : PresentedOn α) [] [] := by rw [h]
  have : relOn (oneOn : PresentedOn α) [] [] := rfl
  rw [← e] at this
  exact this

/-- **N2** (nonzero): no normal form is zero. -/
theorem nfOn_ne_zeroOn (u v : Word α) : nfOn u v ≠ zeroOn := fun h => by
  have e : relOn (nfOn u v) v u = relOn (zeroOn : PresentedOn α) v u := by rw [h]
  have : relOn (nfOn u v) v u :=
    (relEvalOn_nfTermOn u v v u).mpr ⟨[], (appL_nil v).symm, (appL_nil u).symm⟩
  rw [e] at this
  exact this

/-- **N2**: uniqueness of nonzero normal forms (arbitrary alphabet, no decidability). -/
theorem nfOn_injective {u v u' v' : Word α} (h : nfOn u v = nfOn u' v') : u = u' ∧ v = v' :=
  relEvalOn_nf_injective (congrArg relOn h)

theorem fwdWordQ_eq_nfOn (u : Word α) : fwdWordQ u = nfOn u [] := (mulOn_oneOn _).symm

theorem bwdWordQ_eq_nfOn (v : Word α) : bwdWordQ v = nfOn [] v := (oneOn_mulOn _).symm

theorem oneOn_eq_nfOn : (oneOn : PresentedOn α) = nfOn [] [] := (mulOn_oneOn _).symm

/-- Forward words are separated by the presented algebra. -/
theorem fwdWordQ_injective {u u' : Word α} (h : fwdWordQ u = fwdWordQ u') : u = u' := by
  rw [fwdWordQ_eq_nfOn, fwdWordQ_eq_nfOn] at h
  exact (nfOn_injective h).1

theorem fwdOn_injective {x y : α} (h : fwdOn x = fwdOn y) : x = y := by
  rw [← fwdWordQ_single, ← fwdWordQ_single] at h
  have e := fwdWordQ_injective h
  injection e

theorem fwdWordQ_ne_zeroOn (u : Word α) : fwdWordQ u ≠ zeroOn := by
  rw [fwdWordQ_eq_nfOn]; exact nfOn_ne_zeroOn u []

/-! ## P7: the universal evaluation property -/

/-- An arbitrary target: a monoid with an absorbing zero carrying generators indexed by `α` that
satisfy the defining relations (distinct generators with an explicit proof `x ≠ y`). -/
structure PolyGensOn (M : Type) (N : WordAlg.MonoidData M) (α : Type) where
  zero : M
  zero_left : ∀ a, N.op zero a = zero
  zero_right : ∀ a, N.op a zero = zero
  s : α → M
  r : α → M
  rs_self : ∀ x, N.op (r x) (s x) = N.unit
  rs_ne : ∀ x y, x ≠ y → N.op (r x) (s y) = zero

section Universal

variable {M : Type} {N : WordAlg.MonoidData M} (G : PolyGensOn M N α)

/-- Evaluation of raw expressions in the target. -/
def rawEvalOn : RawTermOn α → M
  | RawTermOn.zero => G.zero
  | RawTermOn.one => N.unit
  | RawTermOn.fwd x => G.s x
  | RawTermOn.bwd x => G.r x
  | RawTermOn.mul t u => N.op (rawEvalOn t) (rawEvalOn u)

theorem rawEvalOn_sound {t u : RawTermOn α} (h : PresentedRelOn t u) : rawEvalOn G t = rawEvalOn G u := by
  induction h with
  | step h =>
    cases h with
    | assoc x y z => exact N.assoc _ _ _
    | one_left x => exact N.unit_left _
    | one_right x => exact N.unit_right _
    | zero_left x => exact G.zero_left _
    | zero_right x => exact G.zero_right _
    | match_gen x => exact G.rs_self x
    | distinct_gen x y h => exact G.rs_ne x y h
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul_left u _ ih => exact congrArg (fun a => N.op a (rawEvalOn G u)) ih
  | mul_right t _ ih => exact congrArg (fun a => N.op (rawEvalOn G t) a) ih

/-- **P7**: the induced homomorphism `PresentedOn α → M`. -/
def liftOn : PresentedOn α → M := Quotient.lift (rawEvalOn G) (fun _ _ h => rawEvalOn_sound G h)

theorem liftOn_zeroOn : liftOn G zeroOn = G.zero := rfl
theorem liftOn_oneOn : liftOn G oneOn = N.unit := rfl
theorem liftOn_fwdOn (x : α) : liftOn G (fwdOn x) = G.s x := rfl
theorem liftOn_bwdOn (x : α) : liftOn G (bwdOn x) = G.r x := rfl

theorem liftOn_mulOn (x y : PresentedOn α) : liftOn G (mulOn x y) = N.op (liftOn G x) (liftOn G y) := by
  induction x using ind
  induction y using ind
  rfl

/-- **P7 uniqueness**: a homomorphism of monoids with zero agreeing on the generators equals
`liftOn G`. -/
theorem liftOn_unique (f : PresentedOn α → M) (hz : f zeroOn = G.zero) (h1 : f oneOn = N.unit)
    (hm : ∀ x y, f (mulOn x y) = N.op (f x) (f y)) (hs : ∀ x, f (fwdOn x) = G.s x)
    (hr : ∀ x, f (bwdOn x) = G.r x) (x : PresentedOn α) : f x = liftOn G x := by
  induction x using ind with
  | h t =>
    induction t with
    | zero => exact hz
    | one => exact h1
    | fwd x => exact hs x
    | bwd x => exact hr x
    | mul t u iht ihu =>
      show f (mulOn (mk t) (mk u)) = N.op (liftOn G (mk t)) (liftOn G (mk u))
      rw [hm, iht, ihu]

end Universal

/-- The presented algebra itself as a target of the universal property. -/
def presGensOn (α : Type) : PolyGensOn (PresentedOn α) (presMonoidOn α) α :=
  ⟨zeroOn, zeroOn_mulOn, mulOn_zeroOn, fwdOn, bwdOn, bwdOn_fwdOn, fun _ _ h => bwdOn_fwdOn_ne h⟩

theorem liftOn_self (x : PresentedOn α) : liftOn (presGensOn α) x = x :=
  (liftOn_unique (presGensOn α) (fun y => y) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) x).symm

/-! ## Historical information (S2) -/

/-- **S2**: the quotient map forgets history whenever the alphabet is inhabited: the distinct raw
expressions `R_x S_x` and `one` have the same class. -/
theorem history_noninjective (x : α) :
    RawTermOn.mul (RawTermOn.bwd x) (RawTermOn.fwd x) ≠ RawTermOn.one ∧
    mk (RawTermOn.mul (RawTermOn.bwd x) (RawTermOn.fwd x)) = (mk RawTermOn.one : PresentedOn α) :=
  ⟨bwd_fwd_ne_one x, bwdOn_fwdOn x⟩

/-- **S2**: the quotient map is not injective as soon as `α` has an element. -/
theorem mk_not_injective (x : α) : ¬ (∀ t u : RawTermOn α, mk t = mk u → t = u) :=
  fun h => bwd_fwd_ne_one x (h _ _ (bwdOn_fwdOn x))

/-- The quotient also forgets bracketing (for every alphabet, including the empty one). -/
theorem bracketing_collapse (t u v : RawTermOn α) :
    RawTermOn.mul (RawTermOn.mul t u) v ≠ RawTermOn.mul t (RawTermOn.mul u v) ∧
    mk (RawTermOn.mul (RawTermOn.mul t u) v) = mk (RawTermOn.mul t (RawTermOn.mul u v)) :=
  ⟨bracketing_distinct t u v, mk_sound (PresentedRelOn.step (PresentedStepOn.assoc t u v))⟩

end PresentedOn

end LocalStar

end
