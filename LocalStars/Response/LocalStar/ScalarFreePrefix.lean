module

public import LocalStar.WordStructure

@[expose] public section

/-!
# Task 26 — the scalar-free prefix carrier `PrefixPartial b`

Source dependencies: only the primitive word infrastructure (`Word (Child b)`, `ListOps.appL`,
decidable equality of `Child b`, and the word-monoid lemmas of `LocalStar.WordStructure`).  No
`QStar`, no `FinPot`, no `GEnd`, no `FTree`, no Laplace operator and no DtN response is imported.

* Carrier: `PrefixPartial b = {zero} ∪ (Word (Child b) × Word (Child b))`; `pair u v` is the partial
  address transformation `appL v w ↦ appL u w`.
* Prefix comparison `pcmp v x` (explicit structural recursion): `ext z` (`x = appL v z`, this case
  also covers `v = x` with `z = []`), `ret z` (`v = appL x z`, `z` nonempty), `incomp`.
* Multiplication `mulP` with the three cases A/B/C (`mulP_ext`, `mulP_ret`, `mulP_incomp`), zero
  absorbing, identity `one = pair [] []`.
* Scalar-free partial action on words `act` (`act_mul`: a homomorphism into partial maps of words)
  and its faithfulness (`act_faithful`); associativity is derived from them (`mulP_assoc`).  The
  action is defined independently of the multiplication, so this is not circular.
* Partial inverse `invP` and the inverse-semigroup laws I1–I4, idempotent classification, commuting
  idempotents, uniqueness of inverses (`inverse_unique`).
* Arity cases `b = 0`, `b = 1`, `b ≥ 2`.
* Universal property for polycyclic generators in an arbitrary monoid with zero
  (`polyEval_isHom`, `polyEval_gens`, `polyEval_unique`).
* Intrinsic invariant: the maximal proper idempotents are exactly `pair [c] [c]`.
* One bounded additional candidate: unreduced generator histories `Word (GenSym b)`.
-/

open TreeN ListOps

namespace LocalStar

/-- **The scalar-free carrier** `P_b = {0} ∪ (W_b × W_b)`. -/
inductive PrefixPartial (b : TreeN) where
  | zero : PrefixPartial b
  | pair (u v : Word (Child b)) : PrefixPartial b

namespace PrefixPartial

variable {b : TreeN}

/-! ## Prefix comparison -/

/-- Outcome of comparing two words by prefix. -/
inductive PCmp (b : TreeN) where
  | ext (z : Word (Child b))
  | ret (z : Word (Child b))
  | incomp

/-- Prefix comparison of `v` with `x` (explicit structural recursion). -/
def pcmp : Word (Child b) → Word (Child b) → PCmp b
  | [], x => PCmp.ext x
  | a :: v, [] => PCmp.ret (a :: v)
  | a :: v, c :: x => if a = c then pcmp v x else PCmp.incomp

theorem pcmp_ext_spec : (v x z : Word (Child b)) → pcmp v x = PCmp.ext z → x = appL v z
  | [], _, _, h => PCmp.ext.inj h
  | _ :: _, [], _, h => nomatch h
  | a :: v, c :: x, z, h => by
    have h1 : (if a = c then pcmp v x else PCmp.incomp) = PCmp.ext z := h
    by_cases e : a = c
    · rw [ite_eq_left e] at h1
      rw [pcmp_ext_spec v x z h1, e]
      rfl
    · rw [ite_eq_right e] at h1
      exact nomatch h1

theorem pcmp_ret_spec : (v x z : Word (Child b)) → pcmp v x = PCmp.ret z → v = appL x z
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => PCmp.ret.inj h
  | a :: v, c :: x, z, h => by
    have h1 : (if a = c then pcmp v x else PCmp.incomp) = PCmp.ret z := h
    by_cases e : a = c
    · rw [ite_eq_left e] at h1
      rw [pcmp_ret_spec v x z h1, e]
      rfl
    · rw [ite_eq_right e] at h1
      exact nomatch h1

theorem pcmp_incomp_spec : (v x : Word (Child b)) → pcmp v x = PCmp.incomp →
    ∀ s t : Word (Child b), appL v s ≠ appL x t
  | [], _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: v, c :: x, h => fun s t e => by
    have h1 : (if a = c then pcmp v x else PCmp.incomp) = PCmp.incomp := h
    have e' : a :: appL v s = c :: appL x t := e
    injection e' with ea et
    rw [ite_eq_left ea] at h1
    exact pcmp_incomp_spec v x h1 s t et

theorem pcmp_appL : (v z : Word (Child b)) → pcmp v (appL v z) = PCmp.ext z
  | [], _ => rfl
  | a :: v, z => by
    show (if a = a then pcmp v (appL v z) else PCmp.incomp) = PCmp.ext z
    rw [ite_eq_left rfl]
    exact pcmp_appL v z

theorem pcmp_appL_cons : (x : Word (Child b)) → (a : Child b) → (z : Word (Child b)) →
    pcmp (appL x (a :: z)) x = PCmp.ret (a :: z)
  | [], _, _ => rfl
  | c :: x, a, z => by
    show (if c = c then pcmp (appL x (a :: z)) x else PCmp.incomp) = PCmp.ret (a :: z)
    rw [ite_eq_left rfl]
    exact pcmp_appL_cons x a z

/-! ## Prefix multiplication -/

/-- The product of `pair u v` and `pair x y` from the comparison of `v` with `x`. -/
def mulCmp (u y : Word (Child b)) : PCmp b → PrefixPartial b
  | PCmp.ext z => pair (appL u z) y
  | PCmp.ret z => pair u (appL y z)
  | PCmp.incomp => zero

/-- **Prefix multiplication** (total; zero absorbing). -/
def mulP : PrefixPartial b → PrefixPartial b → PrefixPartial b
  | zero, _ => zero
  | pair _ _, zero => zero
  | pair u v, pair x y => mulCmp u y (pcmp v x)

/-- The identity `pair [] []`. -/
def one : PrefixPartial b := pair [] []

/-- The partial inverse. -/
def invP : PrefixPartial b → PrefixPartial b
  | zero => zero
  | pair u v => pair v u

theorem mulP_pair (u v x y : Word (Child b)) : mulP (pair u v) (pair x y) = mulCmp u y (pcmp v x) := rfl

/-- **Case A**: `(pair u v) * (pair (appL v z) y) = pair (appL u z) y`. -/
theorem mulP_ext (u v z y : Word (Child b)) :
    mulP (pair u v) (pair (appL v z) y) = pair (appL u z) y := by
  rw [mulP_pair, pcmp_appL]
  rfl

/-- **Case B**: `(pair u (appL x z)) * (pair x y) = pair u (appL y z)` (the overlap `z = []`
agrees with case A). -/
theorem mulP_ret (u x z y : Word (Child b)) :
    mulP (pair u (appL x z)) (pair x y) = pair u (appL y z) := by
  cases z with
  | nil =>
    rw [appL_nil, appL_nil]
    have h := mulP_ext u x [] y
    rw [appL_nil, appL_nil] at h
    exact h
  | cons a z =>
    rw [mulP_pair, pcmp_appL_cons]
    rfl

/-- **Case C**: prefix-incomparable middle words give `zero`. -/
theorem mulP_incomp (u y : Word (Child b)) {v x : Word (Child b)}
    (h : ∀ s t : Word (Child b), appL v s ≠ appL x t) : mulP (pair u v) (pair x y) = zero := by
  rw [mulP_pair]
  cases hc : pcmp v x with
  | ext z => exact absurd ((pcmp_ext_spec v x z hc).symm.trans (appL_nil x).symm) (h z [])
  | ret z => exact absurd ((appL_nil v).trans (pcmp_ret_spec v x z hc)) (h [] z)
  | incomp => rfl

/-- The overlap `v = x` resolved by case A. -/
theorem mulP_eq_mid (u v y : Word (Child b)) : mulP (pair u v) (pair v y) = pair u y := by
  have h := mulP_ext u v [] y
  rw [appL_nil, appL_nil] at h
  exact h

/-! ## Zero, identity (P2–P7) -/

/-- **P2**. -/
theorem zero_mulP (p : PrefixPartial b) : mulP zero p = zero := rfl

/-- **P3**. -/
theorem mulP_zero (p : PrefixPartial b) : mulP p zero = zero := by
  cases p <;> rfl

/-- **P4** (left). -/
theorem one_mulP (p : PrefixPartial b) : mulP one p = p := by
  cases p with
  | zero => rfl
  | pair x y => rfl

/-- **P4** (right). -/
theorem mulP_one (p : PrefixPartial b) : mulP p one = p := by
  cases p with
  | zero => rfl
  | pair u v =>
    cases v with
    | nil => exact mulP_eq_mid u [] []
    | cons a v => rfl

/-- **P6**. -/
theorem pair_ne_zero (u v : Word (Child b)) : pair u v ≠ zero := fun h => nomatch h

/-- **P5**. -/
theorem one_ne_zero : (one : PrefixPartial b) ≠ zero := pair_ne_zero [] []

theorem pair_inj {u v u' v' : Word (Child b)} (h : pair u v = pair u' v') : u = u' ∧ v = v' := by
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-- **P7**: every product is either `zero` or a pair (the multiplication is a total function). -/
theorem mulP_total (p q : PrefixPartial b) :
    mulP p q = zero ∨ ∃ u v : Word (Child b), mulP p q = pair u v := by
  cases mulP p q with
  | zero => exact Or.inl rfl
  | pair u v => exact Or.inr ⟨u, v, rfl⟩

/-! ## The scalar-free partial action on words -/

/-- Prefix stripping on words (scalar-free copy of the prefix test). -/
def spre : Word (Child b) → Word (Child b) → Option (Word (Child b))
  | [], x => some x
  | _ :: _, [] => none
  | a :: u, c :: x => if a = c then spre u x else none

theorem spre_appL : (u y : Word (Child b)) → spre u (appL u y) = some y
  | [], _ => rfl
  | a :: u, y => by
    show (if a = a then spre u (appL u y) else none) = some y
    rw [ite_eq_left rfl]
    exact spre_appL u y

theorem eq_of_spre : (u x y : Word (Child b)) → spre u x = some y → x = appL u y
  | [], _, _, h => Option.some.inj h
  | _ :: _, [], _, h => nomatch h
  | a :: u, c :: x, y, h => by
    have h1 : (if a = c then spre u x else none) = some y := h
    by_cases e : a = c
    · rw [ite_eq_left e] at h1
      rw [eq_of_spre u x y h1, e]
      rfl
    · rw [ite_eq_right e] at h1
      exact nomatch h1

theorem spre_appL_bind : (u v x : Word (Child b)) → spre (appL u v) x = (spre u x).bind (spre v)
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | a :: u, v, c :: x => by
    show (if a = c then spre (appL u v) x else none) = (if a = c then spre u x else none).bind (spre v)
    by_cases e : a = c
    · rw [ite_eq_left e, ite_eq_left e]
      exact spre_appL_bind u v x
    · rw [ite_eq_right e, ite_eq_right e]
      rfl

/-- **The scalar-free partial action**: `pair u v` sends `appL v w` to `appL u w`; it is
undefined elsewhere; `zero` is the empty partial map. -/
def act : PrefixPartial b → Word (Child b) → Option (Word (Child b))
  | zero, _ => none
  | pair u v, w => Option.map (appL u) (spre v w)

theorem act_pair_appL (u v w : Word (Child b)) : act (pair u v) (appL v w) = some (appL u w) := by
  show Option.map (appL u) (spre v (appL v w)) = _
  rw [spre_appL]
  rfl

/-- The domain of `pair u v` is exactly the `v`-prefixed words and it acts by prefix replacement. -/
theorem act_pair_some (u v w t : Word (Child b)) :
    act (pair u v) w = some t ↔ ∃ s, w = appL v s ∧ t = appL u s := by
  constructor
  · intro h
    have h' : Option.map (appL u) (spre v w) = some t := h
    cases hs : spre v w with
    | none => rw [hs] at h'; exact nomatch h'
    | some s =>
      rw [hs] at h'
      exact ⟨s, eq_of_spre v w s hs, (Option.some.inj h').symm⟩
  · intro ⟨s, hw, ht⟩
    rw [hw, ht]
    exact act_pair_appL u v s

theorem act_pair_none (u v w : Word (Child b)) :
    act (pair u v) w = none ↔ ∀ s, w ≠ appL v s := by
  constructor
  · intro h s e
    rw [e, act_pair_appL] at h
    exact nomatch h
  · intro h
    show Option.map (appL u) (spre v w) = none
    cases hs : spre v w with
    | none => rfl
    | some s => exact absurd (eq_of_spre v w s hs) (h s)

theorem optBind_none {α β : Type} (x : Option α) : x.bind (fun _ => (none : Option β)) = none := by
  cases x <;> rfl

theorem optBind_assoc {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ) :
    (x.bind f).bind g = x.bind (fun y => (f y).bind g) := by
  cases x <;> rfl

/-- **The action is multiplicative**: `act (p * q) = act p ∘ act q` (partial composition). -/
theorem act_mul (p q : PrefixPartial b) (w : Word (Child b)) :
    act (mulP p q) w = (act q w).bind (act p) := by
  cases p with
  | zero => exact (optBind_none _).symm
  | pair u v =>
    cases q with
    | zero => rfl
    | pair x y =>
      rw [mulP_pair]
      cases hs : spre y w with
      | none =>
        have hq : act (pair x y) w = none := by
          show Option.map (appL x) (spre y w) = none
          rw [hs]
          rfl
        rw [hq]
        cases hc : pcmp v x with
        | ext z =>
          show Option.map (appL (appL u z)) (spre y w) = none
          rw [hs]
          rfl
        | ret z =>
          show Option.map (appL u) (spre (appL y z) w) = none
          rw [spre_appL_bind, hs]
          rfl
        | incomp => rfl
      | some t =>
        have hw := eq_of_spre y w t hs
        have hq : act (pair x y) w = some (appL x t) := by
          rw [hw]
          exact act_pair_appL x y t
        rw [hq]
        show act (mulCmp u y (pcmp v x)) w = act (pair u v) (appL x t)
        cases hc : pcmp v x with
        | ext z =>
          rw [pcmp_ext_spec v x z hc, appL_assoc, act_pair_appL, hw]
          show act (pair (appL u z) y) (appL y t) = _
          rw [act_pair_appL, appL_assoc]
        | ret z =>
          rw [pcmp_ret_spec v x z hc, hw]
          show Option.map (appL u) (spre (appL y z) (appL y t)) =
            Option.map (appL u) (spre (appL x z) (appL x t))
          rw [spre_appL_bind, spre_appL_bind, spre_appL, spre_appL]
        | incomp =>
          show none = act (pair u v) (appL x t)
          refine ((act_pair_none u v _).mpr fun s e => ?_).symm
          exact pcmp_incomp_spec v x hc s t e.symm

theorem appL_eq_left_self {v t : Word (Child b)} (h : appL v t = v) : t = [] :=
  WordAlg.appL_eq_left_self_word h

theorem appL_eq_nil_left {s t : Word (Child b)} (h : appL s t = []) : s = [] :=
  (WordAlg.appL_eq_nil_both h).1

theorem appL_eq_nil_right {s t : Word (Child b)} (h : appL s t = []) : t = [] :=
  (WordAlg.appL_eq_nil_both h).2

/-- **Faithfulness of the scalar-free action**: an element is determined by its partial map. -/
theorem act_faithful {p q : PrefixPartial b} (h : ∀ w, act p w = act q w) : p = q := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | pair x y =>
      have e := h (appL y [])
      rw [act_pair_appL] at e
      exact nomatch e
  | pair u v =>
    cases q with
    | zero =>
      have e := h (appL v [])
      rw [act_pair_appL] at e
      exact nomatch e
    | pair u' v' =>
      have e1 := h (appL v [])
      rw [act_pair_appL] at e1
      obtain ⟨s, hv, hu⟩ := (act_pair_some u' v' _ _).mp e1.symm
      have e2 := h (appL v' [])
      rw [act_pair_appL] at e2
      obtain ⟨s', hv', hu'⟩ := (act_pair_some u v _ _).mp e2
      rw [appL_nil] at hv hu hv' hu'
      have hss : appL s' s = [] := by
        apply appL_eq_left_self (v := v)
        rw [← appL_assoc, ← hv', ← hv]
      rw [appL_eq_nil_left hss] at hv' hu'
      rw [appL_nil] at hv' hu'
      rw [← hv', ← hu']

/-! ## Associativity (P1) -/

/-- **P1: associativity**, from the faithful multiplicative action. -/
theorem mulP_assoc (p q r : PrefixPartial b) : mulP (mulP p q) r = mulP p (mulP q r) :=
  act_faithful fun w => by
    rw [act_mul, act_mul, act_mul, optBind_assoc]
    exact congrArg _ (funext fun y => act_mul p q y)

/-! ## Partial inverse (I1–I4) -/

/-- **I1**. -/
theorem invP_invP (p : PrefixPartial b) : invP (invP p) = p := by
  cases p <;> rfl

/-- **I2**: `(p q)⁻¹ = q⁻¹ p⁻¹`. -/
theorem invP_mulP (p q : PrefixPartial b) : invP (mulP p q) = mulP (invP q) (invP p) := by
  cases p with
  | zero => exact (mulP_zero _).symm
  | pair u v =>
    cases q with
    | zero => rfl
    | pair x y =>
      cases hc : pcmp v x with
      | ext z =>
        rw [pcmp_ext_spec v x z hc, mulP_ext]
        exact (mulP_ret y v z u).symm
      | ret z =>
        rw [pcmp_ret_spec v x z hc, mulP_ret]
        exact (mulP_ext y x z u).symm
      | incomp =>
        rw [mulP_incomp u y (pcmp_incomp_spec v x hc)]
        exact (mulP_incomp y u fun s t e => pcmp_incomp_spec v x hc t s e.symm).symm

/-- **I3**: `p p⁻¹ p = p`. -/
theorem mulP_inv_mulP (p : PrefixPartial b) : mulP (mulP p (invP p)) p = p := by
  cases p with
  | zero => rfl
  | pair u v =>
    show mulP (mulP (pair u v) (pair v u)) (pair u v) = pair u v
    rw [mulP_eq_mid, mulP_eq_mid]

/-- **I4**: `p⁻¹ p p⁻¹ = p⁻¹`. -/
theorem inv_mulP_inv (p : PrefixPartial b) : mulP (mulP (invP p) p) (invP p) = invP p := by
  have h := mulP_inv_mulP (invP p)
  rw [invP_invP] at h
  exact h

/-- The partial inverse is not a group inverse: `p p⁻¹ = pair u u`, which is the identity only for
`u = []`. -/
theorem mulP_invP_pair (u v : Word (Child b)) : mulP (pair u v) (invP (pair u v)) = pair u u :=
  mulP_eq_mid u v u

theorem invP_mulP_pair (u v : Word (Child b)) : mulP (invP (pair u v)) (pair u v) = pair v v :=
  mulP_eq_mid v u v

/-- An element has a two-sided group inverse only if it is the identity:
`p q = 1 ∧ q p = 1 → p = 1`. -/
theorem group_unit_iff (p q : PrefixPartial b) (h1 : mulP p q = one) (h2 : mulP q p = one) :
    p = one := by
  cases p with
  | zero => exact nomatch h1
  | pair u v =>
    cases q with
    | zero => exact nomatch h1
    | pair x y =>
      have key : u = [] ∧ y = [] ∧ x = v := by
        cases hc : pcmp v x with
        | ext z =>
          have hx := pcmp_ext_spec v x z hc
          rw [hx, mulP_ext] at h1
          obtain ⟨a1, a2⟩ := pair_inj h1
          refine ⟨appL_eq_nil_left a1, a2, ?_⟩
          rw [hx, appL_eq_nil_right a1, appL_nil]
        | ret z =>
          have hv := pcmp_ret_spec v x z hc
          rw [hv, mulP_ret] at h1
          obtain ⟨a1, a2⟩ := pair_inj h1
          refine ⟨a1, appL_eq_nil_left a2, ?_⟩
          rw [hv, appL_eq_nil_right a2, appL_nil]
        | incomp =>
          rw [mulP_pair, hc] at h1
          exact nomatch h1
      obtain ⟨hu, hy, hx⟩ := key
      rw [hy, hx, hu, mulP_eq_mid] at h2
      rw [hu, (pair_inj h2).1]
      rfl

/-! ## Idempotents -/

/-- `p` is idempotent. -/
def IsIdem (p : PrefixPartial b) : Prop := mulP p p = p

theorem idem_pair_self (u : Word (Child b)) : IsIdem (pair u u) := mulP_eq_mid u u u

theorem appL_self_nil {z : Word (Child b)} (h : appL z z = []) : z = [] := appL_eq_nil_left h

/-- **Idempotent classification**: the idempotents are exactly `zero` and the `pair u u`. -/
theorem idem_iff (p : PrefixPartial b) : IsIdem p ↔ p = zero ∨ ∃ u, p = pair u u := by
  constructor
  · intro h
    cases p with
    | zero => exact Or.inl rfl
    | pair u v =>
      refine Or.inr ⟨u, ?_⟩
      have h' : mulP (pair u v) (pair u v) = pair u v := h
      cases hc : pcmp v u with
      | ext z =>
        have hu := pcmp_ext_spec v u z hc
        rw [hu, mulP_ext] at h'
        obtain ⟨h1, _⟩ := pair_inj h'
        rw [appL_assoc] at h1
        have hz := WordAlg.appL_eq_self (WordAlg.appL_left_cancel h1)
        rw [hu, hz, appL_nil]
      | ret z =>
        have hv := pcmp_ret_spec v u z hc
        rw [hv, mulP_ret] at h'
        obtain ⟨_, h2⟩ := pair_inj h'
        rw [appL_assoc] at h2
        have hz := WordAlg.appL_eq_self (WordAlg.appL_left_cancel h2)
        rw [hv, hz, appL_nil]
      | incomp =>
        rw [mulP_incomp u v (pcmp_incomp_spec v u hc)] at h'
        exact nomatch h'
  · intro h
    cases h with
    | inl e => rw [e]; rfl
    | inr e =>
      obtain ⟨u, e⟩ := e
      rw [e]
      exact idem_pair_self u

/-- Every nonzero idempotent has the form `pair u u`. -/
theorem idem_nonzero_form {p : PrefixPartial b} (h : IsIdem p) (hp : p ≠ zero) : ∃ u, p = pair u u := by
  cases (idem_iff p).mp h with
  | inl e => exact absurd e hp
  | inr e => exact e

/-- Products of the idempotents `pair u u` and `pair x x`. -/
theorem idem_pair_comm (u x : Word (Child b)) :
    mulP (pair u u) (pair x x) = mulP (pair x x) (pair u u) := by
  cases hc : pcmp u x with
  | ext z =>
    rw [pcmp_ext_spec u x z hc, mulP_ext, mulP_ret]
  | ret z =>
    rw [pcmp_ret_spec u x z hc, mulP_ret, mulP_ext]
  | incomp =>
    rw [mulP_incomp u x (pcmp_incomp_spec u x hc),
      mulP_incomp x u fun s t e => pcmp_incomp_spec u x hc t s e.symm]

/-- **The idempotents commute.** -/
theorem idem_comm {p q : PrefixPartial b} (hp : IsIdem p) (hq : IsIdem q) : mulP p q = mulP q p := by
  cases (idem_iff p).mp hp with
  | inl e => rw [e, mulP_zero]; rfl
  | inr e =>
    obtain ⟨u, e⟩ := e
    cases (idem_iff q).mp hq with
    | inl f => rw [f, mulP_zero]; rfl
    | inr f =>
      obtain ⟨x, f⟩ := f
      rw [e, f]
      exact idem_pair_comm u x

theorem mulP_invP_idem (p : PrefixPartial b) : IsIdem (mulP p (invP p)) := by
  show mulP (mulP p (invP p)) (mulP p (invP p)) = mulP p (invP p)
  rw [← mulP_assoc, mulP_inv_mulP]

/-- **Uniqueness of inverses**: if `p q p = p` and `q p q = q`, then `q = p⁻¹`. -/
theorem inverse_unique (p q : PrefixPartial b) (h1 : mulP (mulP p q) p = p)
    (h2 : mulP (mulP q p) q = q) : q = invP p := by
  have hpxp := mulP_inv_mulP p
  have hxpx := inv_mulP_inv p
  have iyp : IsIdem (mulP q p) := by
    show mulP (mulP q p) (mulP q p) = mulP q p
    rw [← mulP_assoc, h2]
  have ixp : IsIdem (mulP (invP p) p) := by
    show mulP (mulP (invP p) p) (mulP (invP p) p) = mulP (invP p) p
    rw [← mulP_assoc, hxpx]
  have ipy : IsIdem (mulP p q) := by
    show mulP (mulP p q) (mulP p q) = mulP p q
    rw [← mulP_assoc, h1]
  have ipx : IsIdem (mulP p (invP p)) := mulP_invP_idem p
  have ey : q = mulP (invP p) (mulP p q) := by
    calc q = mulP (mulP q p) q := h2.symm
      _ = mulP (mulP q (mulP (mulP p (invP p)) p)) q := by rw [hpxp]
      _ = mulP (mulP (mulP q p) (mulP (invP p) p)) q := by repeat rw [mulP_assoc]
      _ = mulP (mulP (mulP (invP p) p) (mulP q p)) q := by rw [idem_comm iyp ixp]
      _ = mulP (invP p) (mulP p (mulP (mulP q p) q)) := by repeat rw [mulP_assoc]
      _ = mulP (invP p) (mulP p q) := by rw [h2]
  have ex : invP p = mulP (invP p) (mulP p q) := by
    calc invP p = mulP (mulP (invP p) p) (invP p) := hxpx.symm
      _ = mulP (mulP (invP p) (mulP (mulP p q) p)) (invP p) := by rw [h1]
      _ = mulP (invP p) (mulP (mulP p q) (mulP p (invP p))) := by repeat rw [mulP_assoc]
      _ = mulP (invP p) (mulP (mulP p (invP p)) (mulP p q)) := by rw [idem_comm ipy ipx]
      _ = mulP (mulP (mulP (invP p) p) (invP p)) (mulP p q) := by repeat rw [mulP_assoc]
      _ = mulP (invP p) (mulP p q) := by rw [hxpx]
  exact ey.trans ex.symm

/-- **Inverse monoid with zero** (summary of the exact laws): associativity, two-sided identity,
two-sided absorbing zero distinct from the identity, an involutive anti-multiplicative inverse
with `p p⁻¹ p = p`, and commuting idempotents. -/
theorem inverse_monoid_with_zero :
    (∀ p q r : PrefixPartial b, mulP (mulP p q) r = mulP p (mulP q r)) ∧
    (∀ p : PrefixPartial b, mulP one p = p ∧ mulP p one = p) ∧
    (∀ p : PrefixPartial b, mulP zero p = zero ∧ mulP p zero = zero) ∧
    (one : PrefixPartial b) ≠ zero ∧
    (∀ p : PrefixPartial b, invP (invP p) = p) ∧
    (∀ p q : PrefixPartial b, invP (mulP p q) = mulP (invP q) (invP p)) ∧
    (∀ p : PrefixPartial b, mulP (mulP p (invP p)) p = p) ∧
    (∀ p q : PrefixPartial b, IsIdem p → IsIdem q → mulP p q = mulP q p) :=
  ⟨mulP_assoc, fun p => ⟨one_mulP p, mulP_one p⟩, fun p => ⟨zero_mulP p, mulP_zero p⟩, one_ne_zero,
    invP_invP, invP_mulP, mulP_inv_mulP, fun _ _ => idem_comm⟩

/-- The partial inverse reverses the scalar-free action: `act p⁻¹ t = some w ↔ act p w = some t`. -/
theorem act_invP (p : PrefixPartial b) (w t : Word (Child b)) :
    act (invP p) t = some w ↔ act p w = some t := by
  cases p with
  | zero => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | pair u v =>
    show act (pair v u) t = some w ↔ act (pair u v) w = some t
    rw [act_pair_some, act_pair_some]
    exact ⟨fun ⟨s, h1, h2⟩ => ⟨s, h2, h1⟩, fun ⟨s, h1, h2⟩ => ⟨s, h2, h1⟩⟩

/-! ## Arity cases -/

/-- **`b = 0`**: the carrier is exactly `{zero, one}`. -/
theorem arity_zero_carrier (p : PrefixPartial TreeN.zero) : p = zero ∨ p = one := by
  cases p with
  | zero => exact Or.inl rfl
  | pair u v =>
    refine Or.inr ?_
    rw [WordAlg.empty_alphabet_word Child.zero_empty u, WordAlg.empty_alphabet_word Child.zero_empty v]
    rfl

/-- **`b = 0`**: the multiplication is commutative (the two-element monoid `{0, 1}`). -/
theorem arity_zero_comm (p q : PrefixPartial TreeN.zero) : mulP p q = mulP q p := by
  cases arity_zero_carrier p with
  | inl e => rw [e, mulP_zero]; rfl
  | inr e => rw [e, one_mulP, mulP_one]

/-- **`b = 0`**: the partial inverse is the identity map. -/
theorem arity_zero_invP (p : PrefixPartial TreeN.zero) : invP p = p := by
  cases arity_zero_carrier p with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

/-- **`b = 1`**: any two words are prefix-comparable. -/
theorem unary_comparable : (v x : Word (Child TreeN.one)) → pcmp v x ≠ PCmp.incomp
  | [], _ => fun h => nomatch h
  | _ :: _, [] => fun h => nomatch h
  | a :: v, c :: x => fun h => by
    have h1 : (if a = c then pcmp v x else PCmp.incomp) = PCmp.incomp := h
    rw [ite_eq_left ((Child.one_unique a).trans (Child.one_unique c).symm)] at h1
    exact unary_comparable v x h1

/-- **`b = 1`**: no zero divisors: a product of nonzero elements is nonzero. -/
theorem unary_mul_ne_zero {p q : PrefixPartial TreeN.one} (hp : p ≠ zero) (hq : q ≠ zero) :
    mulP p q ≠ zero := by
  cases p with
  | zero => exact absurd rfl hp
  | pair u v =>
    cases q with
    | zero => exact absurd rfl hq
    | pair x y =>
      rw [mulP_pair]
      cases hc : pcmp v x with
      | ext z => exact pair_ne_zero _ _
      | ret z => exact pair_ne_zero _ _
      | incomp => exact absurd hc (unary_comparable v x)

/-- Forward elements multiply by concatenation (every `b`). -/
theorem fwd_mul (u v : Word (Child b)) : mulP (pair u []) (pair v []) = pair (appL u v) [] :=
  mulP_ext u [] v []

/-- Backward elements multiply by reversed concatenation (every `b`). -/
theorem bwd_mul (u v : Word (Child b)) : mulP (pair [] u) (pair [] v) = pair [] (appL v u) :=
  mulP_ret [] [] u v

/-- **`b = 1`**: forward elements commute. -/
theorem unary_fwd_comm (u v : Word (Child TreeN.one)) :
    mulP (pair u []) (pair v []) = mulP (pair v []) (pair u []) := by
  rw [fwd_mul, fwd_mul,
    WordAlg.appL_comm_iff.mpr (fun a c => (Child.one_unique a).trans (Child.one_unique c).symm) u v]

/-- **Every `b` with a child** (in particular `b = 1`): the combined monoid is not commutative,
`R_c S_c = 1` but `S_c R_c = pair [c] [c] ≠ 1`. -/
theorem fwd_bwd_noncomm (c : Child b) :
    mulP (pair [] [c]) (pair [c] []) = one ∧ mulP (pair [c] []) (pair [] [c]) = pair [c] [c] ∧
    pair [c] [c] ≠ (one : PrefixPartial b) :=
  ⟨mulP_eq_mid [] [c] [], mulP_eq_mid [c] [] [c], fun h => nomatch (pair_inj h).1⟩

/-- **`b ≥ 2`**: distinct children give nonzero elements with zero product. -/
theorem distinct_children_zero_product {c d : Child b} (h : c ≠ d) :
    mulP (pair [] [c]) (pair [d] []) = zero ∧ pair [] [c] ≠ (zero : PrefixPartial b) ∧
    pair [d] [] ≠ (zero : PrefixPartial b) :=
  ⟨mulP_incomp [] [] fun _ _ e => by
      injection e with e1 _
      exact h e1,
    pair_ne_zero _ _, pair_ne_zero _ _⟩

/-! ## Universal property for polycyclic generators -/

/-- An explicit target: a monoid with an absorbing zero. -/
structure MonoidZeroData (M : Type) where
  mon : WordAlg.MonoidData M
  zero : M
  zero_left : ∀ a, mon.op zero a = zero
  zero_right : ∀ a, mon.op a zero = zero

/-- Polycyclic generators in a monoid with zero: `r_c s_c = 1`, `r_c s_d = 0` for `c ≠ d`. -/
structure PolyGens (M : Type) (N : MonoidZeroData M) (b : TreeN) where
  s : Child b → M
  r : Child b → M
  rs_self : ∀ c, N.mon.op (r c) (s c) = N.mon.unit
  rs_ne : ∀ c d, c ≠ d → N.mon.op (r c) (s d) = N.zero

/-- `PrefixPartial b` as a monoid with zero. -/
def prefixMonoid (b : TreeN) : MonoidZeroData (PrefixPartial b) :=
  ⟨⟨mulP, one, mulP_assoc, one_mulP, mulP_one⟩, zero, zero_mulP, mulP_zero⟩

/-- The canonical polycyclic generators `s_c = pair [c] []`, `r_c = pair [] [c]`. -/
def prefixGens (b : TreeN) : PolyGens (PrefixPartial b) (prefixMonoid b) b :=
  ⟨fun c => pair [c] [], fun c => pair [] [c], fun c => mulP_eq_mid [] [c] [],
    fun _ _ h => (distinct_children_zero_product h).1⟩

section Universal

variable {M : Type} {N : MonoidZeroData M} (G : PolyGens M N b)

/-- Forward word value `S(c :: u) = s_c S(u)`. -/
def sW (u : Word (Child b)) : M := WordAlg.lift N.mon G.s u

/-- Backward word value `R(c :: v) = R(v) r_c`. -/
def rW : Word (Child b) → M
  | [] => N.mon.unit
  | c :: v => N.mon.op (rW v) (G.r c)

/-- Value of a comparison outcome. -/
def cmpVal : PCmp b → M
  | PCmp.ext z => sW G z
  | PCmp.ret z => rW G z
  | PCmp.incomp => N.zero

/-- **Evaluation map** `pair u v ↦ S(u) R(v)`, `zero ↦ 0`. -/
def polyEval : PrefixPartial b → M
  | zero => N.zero
  | pair u v => N.mon.op (sW G u) (rW G v)

theorem rW_appL (y : Word (Child b)) (z : Word (Child b)) :
    rW G (appL y z) = N.mon.op (rW G z) (rW G y) := by
  induction y with
  | nil => exact (N.mon.unit_right _).symm
  | cons c y ih =>
    show N.mon.op (rW G (appL y z)) (G.r c) = N.mon.op (rW G z) (N.mon.op (rW G y) (G.r c))
    rw [ih, N.mon.assoc]

theorem sW_appL (u z : Word (Child b)) : sW G (appL u z) = N.mon.op (sW G u) (sW G z) :=
  WordAlg.lift_appL N.mon G.s u z

/-- The key relation: `R(v) S(x)` is the value of the prefix comparison of `v` with `x`. -/
theorem rs_pcmp : (v x : Word (Child b)) → N.mon.op (rW G v) (sW G x) = cmpVal G (pcmp v x)
  | [], x => N.mon.unit_left _
  | a :: v, [] => N.mon.unit_right _
  | a :: v, c :: x => by
    show N.mon.op (N.mon.op (rW G v) (G.r a)) (N.mon.op (G.s c) (sW G x)) =
      cmpVal G (if a = c then pcmp v x else PCmp.incomp)
    rw [N.mon.assoc, ← N.mon.assoc (G.r a)]
    by_cases e : a = c
    · rw [ite_eq_left e, ← e, G.rs_self, N.mon.unit_left]
      exact rs_pcmp v x
    · rw [ite_eq_right e, G.rs_ne a c e, N.zero_left, N.zero_right]
      rfl

/-- **The evaluation is a homomorphism of monoids with zero.** -/
theorem polyEval_isHom :
    polyEval G zero = N.zero ∧ polyEval G one = N.mon.unit ∧
    ∀ p q, polyEval G (mulP p q) = N.mon.op (polyEval G p) (polyEval G q) := by
  refine ⟨rfl, N.mon.unit_left _, fun p q => ?_⟩
  cases p with
  | zero => exact (N.zero_left _).symm
  | pair u v =>
    cases q with
    | zero => exact (N.zero_right _).symm
    | pair x y =>
      show polyEval G (mulCmp u y (pcmp v x)) =
        N.mon.op (N.mon.op (sW G u) (rW G v)) (N.mon.op (sW G x) (rW G y))
      rw [N.mon.assoc, ← N.mon.assoc (rW G v), rs_pcmp]
      cases pcmp v x with
      | ext z =>
        show N.mon.op (sW G (appL u z)) (rW G y) = N.mon.op (sW G u) (N.mon.op (sW G z) (rW G y))
        rw [sW_appL, N.mon.assoc]
      | ret z =>
        show N.mon.op (sW G u) (rW G (appL y z)) = N.mon.op (sW G u) (N.mon.op (rW G z) (rW G y))
        rw [rW_appL]
      | incomp =>
        show N.zero = N.mon.op (sW G u) (N.mon.op N.zero (rW G y))
        rw [N.zero_left, N.zero_right]

/-- The evaluation sends the canonical generators to the given ones. -/
theorem polyEval_gens (c : Child b) :
    polyEval G (pair [c] []) = G.s c ∧ polyEval G (pair [] [c]) = G.r c :=
  ⟨(N.mon.unit_right _).trans (N.mon.unit_right _),
    (N.mon.unit_left _).trans (N.mon.unit_left _)⟩

/-- Generation: `pair u v = (pair u []) (pair [] v)`. -/
theorem pair_factor (u v : Word (Child b)) : pair u v = mulP (pair u []) (pair [] v) :=
  (mulP_eq_mid u [] v).symm

theorem pair_fwd_cons (c : Child b) (u : Word (Child b)) :
    pair (c :: u) [] = mulP (pair [c] []) (pair u []) := (fwd_mul [c] u).symm

theorem pair_bwd_cons (c : Child b) (v : Word (Child b)) :
    pair [] (c :: v) = mulP (pair [] v) (pair [] [c]) := (bwd_mul v [c]).symm

/-- **Uniqueness**: a homomorphism of monoids with zero agreeing with the generators is the
evaluation map. -/
theorem polyEval_unique (f : PrefixPartial b → M) (hz : f zero = N.zero) (h1 : f one = N.mon.unit)
    (hm : ∀ p q, f (mulP p q) = N.mon.op (f p) (f q))
    (hs : ∀ c, f (pair [c] []) = G.s c) (hr : ∀ c, f (pair [] [c]) = G.r c) :
    ∀ p, f p = polyEval G p := by
  have hfw : ∀ u, f (pair u []) = sW G u := by
    intro u
    induction u with
    | nil => exact h1
    | cons c u ih =>
      rw [pair_fwd_cons, hm, hs, ih]
      rfl
  have hbw : ∀ v, f (pair [] v) = rW G v := by
    intro v
    induction v with
    | nil => exact h1
    | cons c v ih =>
      rw [pair_bwd_cons, hm, hr, ih]
      rfl
  intro p
  cases p with
  | zero => exact hz
  | pair u v =>
    calc f (pair u v) = f (mulP (pair u []) (pair [] v)) := by rw [← pair_factor]
      _ = N.mon.op (sW G u) (rW G v) := by rw [hm, hfw, hbw]

end Universal

/-- Applied to the canonical generators the evaluation is the identity map. -/
theorem polyEval_self (p : PrefixPartial b) : polyEval (prefixGens b) p = p :=
  (polyEval_unique (prefixGens b) (fun q => q) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) p).symm

/-! ## Intrinsic invariant: maximal proper idempotents -/

/-- `e` is a maximal proper nonzero idempotent: an idempotent different from `zero` and `one`,
such that every idempotent `f ≠ one` above it (`e f = e`) equals it.  Stated without word labels. -/
def MaxProperIdem (e : PrefixPartial b) : Prop :=
  IsIdem e ∧ e ≠ zero ∧ e ≠ one ∧ ∀ f, IsIdem f → mulP e f = e → f ≠ one → f = e

/-- The idempotent order on the `pair u u`: `pair u u ≤ pair v v` iff `v` is a prefix of `u`. -/
theorem idem_le_iff (u v : Word (Child b)) :
    mulP (pair u u) (pair v v) = pair u u ↔ ∃ z, u = appL v z := by
  constructor
  · intro h
    cases hc : pcmp u v with
    | ext z =>
      have hv := pcmp_ext_spec u v z hc
      rw [hv, mulP_ext] at h
      obtain ⟨h1, _⟩ := pair_inj h
      exact ⟨[], (h1.symm.trans hv.symm).trans (appL_nil v).symm⟩
    | ret z => exact ⟨z, pcmp_ret_spec u v z hc⟩
    | incomp =>
      rw [mulP_incomp u v (pcmp_incomp_spec u v hc)] at h
      exact nomatch h
  · intro ⟨z, hz⟩
    rw [hz]
    exact mulP_ret (appL v z) v z v

theorem single_prefix {c : Child b} {w z : Word (Child b)} (h : [c] = appL w z) : w = [] ∨ w = [c] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons a w =>
    refine Or.inr ?_
    have h' : c :: [] = a :: appL w z := h
    injection h' with e1 e2
    rw [appL_eq_nil_left e2.symm, e1]

/-- **The maximal proper idempotents are exactly the first-level prefix projections
`pair [c] [c]`.** -/
theorem maxProperIdem_iff (e : PrefixPartial b) : MaxProperIdem e ↔ ∃ c : Child b, e = pair [c] [c] := by
  constructor
  · intro ⟨hi, hz, h1, hmax⟩
    obtain ⟨u, hu⟩ := idem_nonzero_form hi hz
    cases u with
    | nil => exact absurd hu h1
    | cons c u =>
      refine ⟨c, (hmax (pair [c] [c]) (idem_pair_self [c]) ?_ (fun h => nomatch (pair_inj h).1)).symm⟩
      rw [hu]
      exact (idem_le_iff (c :: u) [c]).mpr ⟨u, rfl⟩
  · intro ⟨c, hc⟩
    rw [hc]
    have hne1 : pair [c] [c] ≠ (one : PrefixPartial b) := fun h => nomatch (pair_inj h).1
    refine ⟨idem_pair_self [c], ⟨pair_ne_zero [c] [c], ⟨hne1, fun f hf hle hf1 => ?_⟩⟩⟩
    cases (idem_iff f).mp hf with
    | inl e =>
      rw [e, mulP_zero] at hle
      exact nomatch hle
    | inr e =>
      obtain ⟨w, hw⟩ := e
      rw [hw] at hle hf1 ⊢
      obtain ⟨z, hz⟩ := (idem_le_iff [c] w).mp hle
      cases single_prefix hz with
      | inl h0 => rw [h0] at hf1; exact absurd rfl hf1
      | inr h0 => rw [h0]

theorem pair_single_injective {c d : Child b} (h : pair [c] [c] = (pair [d] [d] : PrefixPartial b)) : c = d := by
  have h1 := (pair_inj h).1
  injection h1

/-- Distinct maximal proper idempotents are orthogonal. -/
theorem maxProperIdem_orth {c d : Child b} (h : c ≠ d) :
    mulP (pair [c] [c]) (pair [d] [d]) = (zero : PrefixPartial b) :=
  mulP_incomp [c] [d] fun _ _ e => by
    injection e with e1 _
    exact h e1

/-- Every idempotent other than `zero` and `one` lies below exactly one maximal proper idempotent. -/
theorem below_unique_max {e : PrefixPartial b} (hi : IsIdem e) (hz : e ≠ zero) (h1 : e ≠ one) :
    ∃ c : Child b, mulP e (pair [c] [c]) = e ∧ ∀ d : Child b, mulP e (pair [d] [d]) = e → d = c := by
  obtain ⟨u, hu⟩ := idem_nonzero_form hi hz
  cases u with
  | nil => exact absurd hu h1
  | cons c u =>
    rw [hu]
    refine ⟨c, (idem_le_iff (c :: u) [c]).mpr ⟨u, rfl⟩, fun d hd => ?_⟩
    obtain ⟨z, hz'⟩ := (idem_le_iff (c :: u) [d]).mp hd
    injection hz' with e1 _
    exact e1.symm

/-- **`b = 0`**: there is no maximal proper idempotent. -/
theorem arity_zero_no_max (e : PrefixPartial TreeN.zero) : ¬ MaxProperIdem e := fun h =>
  let ⟨c, _⟩ := (maxProperIdem_iff e).mp h
  Child.zero_empty c

/-- **Invariance**: a multiplicative bijection (with multiplicative inverse) fixing `zero` and
`one` maps maximal proper idempotents to maximal proper idempotents. -/
theorem iso_preserves_max {b' : TreeN} (phi : PrefixPartial b → PrefixPartial b')
    (psi : PrefixPartial b' → PrefixPartial b) (hpsi : ∀ p, psi (phi p) = p) (hphi : ∀ q, phi (psi q) = q)
    (hm : ∀ p q, phi (mulP p q) = mulP (phi p) (phi q)) (hm' : ∀ p q, psi (mulP p q) = mulP (psi p) (psi q))
    (hz : phi zero = zero) (h1 : phi one = one) {e : PrefixPartial b} (he : MaxProperIdem e) :
    MaxProperIdem (phi e) := by
  obtain ⟨hi, hez, he1, hmax⟩ := he
  have hz' : psi zero = zero := by rw [← hz, hpsi]
  have h1' : psi one = one := by rw [← h1, hpsi]
  refine ⟨?_, fun h => hez ?_, fun h => he1 ?_, fun f hf hle hf1 => ?_⟩
  · show mulP (phi e) (phi e) = phi e
    rw [← hm, hi]
  · rw [← hpsi e, h, hz']
  · rw [← hpsi e, h, h1']
  · have hf' : IsIdem (psi f) := by
      show mulP (psi f) (psi f) = psi f
      rw [← hm', hf]
    have hle' : mulP e (psi f) = e := by
      rw [← hpsi e, ← hm', hle]
    have hf1' : psi f ≠ one := fun h => hf1 (by rw [← hphi f, h, h1])
    rw [← hphi f, hmax (psi f) hf' hle' hf1']

/-- Consequently such an isomorphism `PrefixPartial b ≅ PrefixPartial b'` sends each first-level
projection `pair [c] [c]` to some `pair [c'] [c']`, injectively in `c`. -/
theorem iso_first_level {b' : TreeN} (phi : PrefixPartial b → PrefixPartial b')
    (psi : PrefixPartial b' → PrefixPartial b) (hpsi : ∀ p, psi (phi p) = p) (hphi : ∀ q, phi (psi q) = q)
    (hm : ∀ p q, phi (mulP p q) = mulP (phi p) (phi q)) (hm' : ∀ p q, psi (mulP p q) = mulP (psi p) (psi q))
    (hz : phi zero = zero) (h1 : phi one = one) :
    (∀ c : Child b, ∃ c' : Child b', phi (pair [c] [c]) = pair [c'] [c']) ∧
    (∀ c d : Child b, phi (pair [c] [c]) = phi (pair [d] [d]) → c = d) :=
  ⟨fun c => (maxProperIdem_iff _).mp
      (iso_preserves_max phi psi hpsi hphi hm hm' hz h1 ((maxProperIdem_iff _).mpr ⟨c, rfl⟩)),
    fun c d h => pair_single_injective (by rw [← hpsi (pair [c] [c]), h, hpsi])⟩

/-! ## Additional candidate: unreduced generator histories -/

/-- Generator symbols: forward `S_c` and backward `R_c`. -/
inductive GenSym (b : TreeN) where
  | fwd (c : Child b)
  | bwd (c : Child b)

/-- Value of a symbol. -/
def symVal : GenSym b → PrefixPartial b
  | GenSym.fwd c => pair [c] []
  | GenSym.bwd c => pair [] [c]

/-- Evaluation of an unreduced history (a word of generator symbols, head applied last). -/
def evalSym : Word (GenSym b) → PrefixPartial b
  | [] => one
  | g :: l => mulP (symVal g) (evalSym l)

/-- Concatenation of histories evaluates to the product. -/
theorem evalSym_appL (l m : Word (GenSym b)) : evalSym (appL l m) = mulP (evalSym l) (evalSym m) := by
  induction l with
  | nil => exact (one_mulP _).symm
  | cons g l ih =>
    show mulP (symVal g) (evalSym (appL l m)) = mulP (mulP (symVal g) (evalSym l)) (evalSym m)
    rw [ih, mulP_assoc]

/-- The forward history of a word. -/
def fwdHist : Word (Child b) → Word (GenSym b)
  | [] => []
  | c :: u => GenSym.fwd c :: fwdHist u

/-- The backward history of a word (`R(c :: v) = R(v) R_c`). -/
def bwdHist : Word (Child b) → Word (GenSym b)
  | [] => []
  | c :: v => appL (bwdHist v) [GenSym.bwd c]

theorem evalSym_fwd (u : Word (Child b)) : evalSym (fwdHist u) = pair u [] := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    show mulP (pair [c] []) (evalSym (fwdHist u)) = _
    rw [ih]
    exact (pair_fwd_cons c u).symm

theorem evalSym_bwd (v : Word (Child b)) : evalSym (bwdHist v) = pair [] v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    show evalSym (appL (bwdHist v) [GenSym.bwd c]) = _
    rw [evalSym_appL, ih, pair_bwd_cons]
    exact congrArg _ (mulP_one _)

/-- Every nonzero element is the value of a history. -/
theorem evalSym_onto (u v : Word (Child b)) : ∃ l : Word (GenSym b), evalSym l = pair u v :=
  ⟨appL (fwdHist u) (bwdHist v), by rw [evalSym_appL, evalSym_fwd, evalSym_bwd, ← pair_factor]⟩

/-- **History is not retained**: for every child `c`, the nonempty history `R_c S_c` and the empty
history have the same value. -/
theorem evalSym_not_injective (c : Child b) :
    evalSym [GenSym.bwd c, GenSym.fwd c] = evalSym [] ∧ [GenSym.bwd c, GenSym.fwd c] ≠ ([] : Word (GenSym b)) := by
  refine ⟨?_, fun h => nomatch h⟩
  show mulP (pair [] [c]) (mulP (pair [c] []) one) = one
  rw [mulP_one]
  exact mulP_eq_mid [] [c] []

/-- **`b = 1`**: no history evaluates to `zero`. -/
theorem unary_evalSym_ne_zero (l : Word (GenSym TreeN.one)) : evalSym l ≠ zero := by
  induction l with
  | nil => exact one_ne_zero
  | cons g l ih =>
    refine unary_mul_ne_zero ?_ ih
    cases g <;> exact pair_ne_zero _ _

end PrefixPartial

end LocalStar
end
