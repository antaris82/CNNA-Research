module

public import LocalStar.GenericPrefixPresentation

@[expose] public section

/-!
# Task 29 — generic normal forms, completeness and the constructive word problem

Source dependencies: only the generic presentation (`LocalStar.GenericPrefixPresentation`).

Two levels of decidability are kept apart.

* **Propositional decidability** `∀ x y : α, x = y ∨ x ≠ y` (a hypothesis, not an instance).
  Under it every element is `zero` or a normal form `S(u) R(v)` (**N1**, `nf_exists_of_dec`), and
  the relations are complete for the relational model (**N4**, `completeness_of_dec`).  Conversely
  normal-form existence **implies** propositional decidability of equality on `α`
  (`dec_of_nf_exists`); hence `nf_exists_iff_dec`: for an arbitrary alphabet N1 is *equivalent* to
  propositional decidability of equality, and is therefore not provable for an arbitrary type
  without a classical principle.  (N2 uniqueness needs nothing; see `nfOn_injective`.)
* **Computational decidability** `[DecidableEq α]` (an explicit instance argument).  Under it the
  constructive normalizer `normalizeOn` (**N5**) is correct (**N6**, `normalizeOn_correct`), sound
  (`normalizeOn_sound`) and decides the word problem (**N7**, `word_problem_on`,
  `decPresentedRelOn`, `decEqPresentedOn`).
-/

open ListOps

namespace LocalStar

namespace PresentedOn

open RawTermOn

variable {α : Type}

/-! ## Products of normal forms in the presentation -/

theorem nf_mul_reassoc (u v x y : Word α) :
    mulOn (nfOn u v) (nfOn x y) =
      mulOn (fwdWordQ u) (mulOn (mulOn (bwdWordQ v) (fwdWordQ x)) (bwdWordQ y)) := by
  rw [nfOn_eq, nfOn_eq, mulOn_assoc, ← mulOn_assoc (bwdWordQ v)]

theorem nf_mul_fwd (u y z : Word α) :
    mulOn (fwdWordQ u) (mulOn (fwdWordQ z) (bwdWordQ y)) = nfOn (appL u z) y := by
  rw [nfOn_eq, fwdWordQ_appL, mulOn_assoc]

theorem nf_mul_bwd (u y z : Word α) :
    mulOn (fwdWordQ u) (mulOn (bwdWordQ z) (bwdWordQ y)) = nfOn u (appL y z) := by
  rw [nfOn_eq, bwdWordQ_appL]

theorem nf_mul_zero (u y : Word α) : mulOn (fwdWordQ u) (mulOn zeroOn (bwdWordQ y)) = zeroOn := by
  rw [zeroOn_mulOn, mulOn_zeroOn]

theorem bwdOn_eq_nfOn (x : α) : bwdOn x = nfOn [] [x] := by
  rw [← bwdWordQ_eq_nfOn]; exact (oneOn_mulOn _).symm

theorem fwdOn_eq_nfOn (x : α) : fwdOn x = nfOn [x] [] := by
  rw [← fwdWordQ_eq_nfOn, fwdWordQ_single]

/-! ## Propositional decidability: N1, N4 and the converse -/

/-- Prefix comparison inside the presentation, using only propositional decidability. -/
theorem bwd_fwd_trichotomy (hd : ∀ x y : α, x = y ∨ x ≠ y) : (v x : Word α) →
    (∃ z, mulOn (bwdWordQ v) (fwdWordQ x) = fwdWordQ z) ∨
    (∃ z, mulOn (bwdWordQ v) (fwdWordQ x) = bwdWordQ z) ∨
    mulOn (bwdWordQ v) (fwdWordQ x) = zeroOn
  | [], x => Or.inl ⟨x, oneOn_mulOn _⟩
  | a :: v, [] => Or.inr (Or.inl ⟨a :: v, mulOn_oneOn _⟩)
  | a :: v, c :: x => by
    cases hd a c with
    | inl e =>
      rw [e, bwd_fwd_cons_cancel]
      exact bwd_fwd_trichotomy hd v x
    | inr ne => exact Or.inr (Or.inr (bwd_fwd_clash ne v x))

/-- The predicate "is zero or a normal form". -/
def IsNFOn (p : PresentedOn α) : Prop := p = zeroOn ∨ ∃ u v, p = nfOn u v

theorem nf_mul_isNF (hd : ∀ x y : α, x = y ∨ x ≠ y) (u v x y : Word α) :
    IsNFOn (mulOn (nfOn u v) (nfOn x y)) := by
  rw [nf_mul_reassoc]
  rcases bwd_fwd_trichotomy hd v x with ⟨z, hz⟩ | ⟨z, hz⟩ | hz
  · rw [hz, nf_mul_fwd]; exact Or.inr ⟨_, _, rfl⟩
  · rw [hz, nf_mul_bwd]; exact Or.inr ⟨_, _, rfl⟩
  · rw [hz, nf_mul_zero]; exact Or.inl rfl

theorem isNF_mul (hd : ∀ x y : α, x = y ∨ x ≠ y) {p q : PresentedOn α} (hp : IsNFOn p)
    (hq : IsNFOn q) : IsNFOn (mulOn p q) := by
  rcases hp with hp | ⟨u, v, hp⟩
  · rw [hp, zeroOn_mulOn]; exact Or.inl rfl
  · rcases hq with hq | ⟨x, y, hq⟩
    · rw [hq, mulOn_zeroOn]; exact Or.inl rfl
    · rw [hp, hq]; exact nf_mul_isNF hd u v x y

/-- **N1** (propositional form): under propositional decidability of equality on `α`, every
element of the presented algebra is `zero` or a normal form `S(u) R(v)`. -/
theorem nf_exists_of_dec (hd : ∀ x y : α, x = y ∨ x ≠ y) (p : PresentedOn α) : IsNFOn p := by
  induction p using ind with
  | h t =>
    induction t with
    | zero => exact Or.inl rfl
    | one => exact Or.inr ⟨[], [], oneOn_eq_nfOn⟩
    | fwd x => exact Or.inr ⟨[x], [], fwdOn_eq_nfOn x⟩
    | bwd x => exact Or.inr ⟨[], [x], bwdOn_eq_nfOn x⟩
    | mul t u iht ihu => exact isNF_mul hd iht ihu

/-- **The converse**: normal-form existence forces propositional decidability of equality on the
alphabet (via the products `R_x S_y`). -/
theorem dec_of_nf_exists (h : ∀ p : PresentedOn α, IsNFOn p) (x y : α) : x = y ∨ x ≠ y := by
  rcases h (mulOn (bwdOn x) (fwdOn y)) with hz | ⟨u, v, hn⟩
  · refine Or.inr fun e => zeroOn_ne_oneOn (α := α) ?_
    rw [← hz, e, bwdOn_fwdOn]
  · refine Or.inl ?_
    have hr : relOn (nfOn u v) v u :=
      (relEvalOn_nfTermOn u v v u).mpr ⟨[], (appL_nil v).symm, (appL_nil u).symm⟩
    rw [← hn] at hr
    obtain ⟨m, h1, h2⟩ := hr
    have e : y :: v = x :: u := (h1 : m = y :: v).symm.trans (h2 : m = x :: u)
    injection e with e1 _
    exact e1.symm

/-- **N1 characterization**: for an arbitrary alphabet, every element is zero or a normal form
**iff** equality on `α` is propositionally decidable. -/
theorem nf_exists_iff_dec : (∀ p : PresentedOn α, IsNFOn p) ↔ ∀ x y : α, x = y ∨ x ≠ y :=
  ⟨dec_of_nf_exists, nf_exists_of_dec⟩

/-- The relational model separates `zero` from the normal forms. -/
theorem relOn_isNF_injective {p q : PresentedOn α} (hp : IsNFOn p) (hq : IsNFOn q)
    (h : relOn p = relOn q) : p = q := by
  rcases hp with hp | ⟨u, v, hp⟩ <;> rcases hq with hq | ⟨x, y, hq⟩
  · rw [hp, hq]
  · exfalso
    have hr : relOn (nfOn x y) y x :=
      (relEvalOn_nfTermOn x y y x).mpr ⟨[], (appL_nil y).symm, (appL_nil x).symm⟩
    rw [← hq, ← h, hp] at hr
    exact hr
  · exfalso
    have hr : relOn (nfOn u v) v u :=
      (relEvalOn_nfTermOn u v v u).mpr ⟨[], (appL_nil v).symm, (appL_nil u).symm⟩
    rw [← hp, h, hq] at hr
    exact hr
  · rw [hp, hq] at h ⊢
    obtain ⟨e1, e2⟩ := relEvalOn_nf_injective h
    rw [e1, e2]

/-- **N4 completeness** (under propositional decidability): two raw expressions are related by
the generated congruence iff they denote the same relation on words. -/
theorem completeness_of_dec (hd : ∀ x y : α, x = y ∨ x ≠ y) (t u : RawTermOn α) :
    PresentedRelOn t u ↔ relEvalOn t = relEvalOn u :=
  ⟨relEvalOn_sound, fun h => (mk_eq_iff t u).mp
    (relOn_isNF_injective (nf_exists_of_dec hd (mk t)) (nf_exists_of_dec hd (mk u)) h)⟩

/-! ## Computational decidability: the constructive normalizer -/

/-- Normal-form data: `zero` or a pair of words `(u, v)` standing for `S(u) R(v)`. -/
inductive NormalFormOn (α : Type) where
  | zero : NormalFormOn α
  | pair (u v : Word α) : NormalFormOn α

/-- Outcome of a prefix comparison. -/
inductive PCmpOn (α : Type) where
  | ext (z : Word α)
  | ret (z : Word α)
  | incomp

section Computable

variable [DecidableEq α]

/-- Prefix comparison of `v` with `x` (explicit `DecidableEq α`). -/
def pcmpOn : Word α → Word α → PCmpOn α
  | [], x => PCmpOn.ext x
  | a :: v, [] => PCmpOn.ret (a :: v)
  | a :: v, c :: x => if a = c then pcmpOn v x else PCmpOn.incomp

/-- Product of normal-form data. -/
def nfMulOn : NormalFormOn α → NormalFormOn α → NormalFormOn α
  | NormalFormOn.zero, _ => NormalFormOn.zero
  | NormalFormOn.pair _ _, NormalFormOn.zero => NormalFormOn.zero
  | NormalFormOn.pair u v, NormalFormOn.pair x y =>
    match pcmpOn v x with
    | PCmpOn.ext z => NormalFormOn.pair (appL u z) y
    | PCmpOn.ret z => NormalFormOn.pair u (appL y z)
    | PCmpOn.incomp => NormalFormOn.zero

/-- **N5**: the constructive normalizer. -/
def normalizeOn : RawTermOn α → NormalFormOn α
  | RawTermOn.zero => NormalFormOn.zero
  | RawTermOn.one => NormalFormOn.pair [] []
  | RawTermOn.fwd x => NormalFormOn.pair [x] []
  | RawTermOn.bwd x => NormalFormOn.pair [] [x]
  | RawTermOn.mul t u => nfMulOn (normalizeOn t) (normalizeOn u)

end Computable

/-- The class of normal-form data. -/
def nfToQ : NormalFormOn α → PresentedOn α
  | NormalFormOn.zero => zeroOn
  | NormalFormOn.pair u v => nfOn u v

/-- The raw expression of normal-form data. -/
def nfToRaw : NormalFormOn α → RawTermOn α
  | NormalFormOn.zero => RawTermOn.zero
  | NormalFormOn.pair u v => nfTermOn u v

theorem mk_nfToRaw (p : NormalFormOn α) : mk (nfToRaw p) = nfToQ p := by
  cases p <;> rfl

/-- Normal-form data are uniquely determined by their class (**N2**, including zero). -/
theorem nfToQ_injective {p q : NormalFormOn α} (h : nfToQ p = nfToQ q) : p = q := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | pair x y => exact absurd h.symm (nfOn_ne_zeroOn x y)
  | pair u v =>
    cases q with
    | zero => exact absurd h (nfOn_ne_zeroOn u v)
    | pair x y =>
      obtain ⟨e1, e2⟩ := nfOn_injective h
      rw [e1, e2]

/-- Decidable equality of normal-form data (explicit `DecidableEq α`). -/
def decEqNormalFormOn [DecidableEq α] : (p q : NormalFormOn α) → Decidable (p = q)
  | NormalFormOn.zero, NormalFormOn.zero => isTrue rfl
  | NormalFormOn.zero, NormalFormOn.pair _ _ => isFalse fun h => nomatch h
  | NormalFormOn.pair _ _, NormalFormOn.zero => isFalse fun h => nomatch h
  | NormalFormOn.pair u v, NormalFormOn.pair x y =>
    if hu : u = x then
      if hv : v = y then isTrue (by rw [hu, hv])
      else isFalse fun h => by injection h with _ h2; exact hv h2
    else isFalse fun h => by injection h with h1 _; exact hu h1

instance instDecEqNormalFormOn [DecidableEq α] : DecidableEq (NormalFormOn α) := decEqNormalFormOn

section Correctness

variable [DecidableEq α]

def pcmpVal : PCmpOn α → PresentedOn α
  | PCmpOn.ext z => fwdWordQ z
  | PCmpOn.ret z => bwdWordQ z
  | PCmpOn.incomp => zeroOn

theorem bwd_fwd_pcmpOn : (v x : Word α) → mulOn (bwdWordQ v) (fwdWordQ x) = pcmpVal (pcmpOn v x)
  | [], x => oneOn_mulOn _
  | a :: v, [] => mulOn_oneOn _
  | a :: v, c :: x => by
    show _ = pcmpVal (if a = c then pcmpOn v x else PCmpOn.incomp)
    by_cases e : a = c
    · rw [ite_eq_left e, e, bwd_fwd_cons_cancel]
      exact bwd_fwd_pcmpOn v x
    · rw [ite_eq_right e]
      exact bwd_fwd_clash e v x

theorem nfToQ_nfMulOn (p q : NormalFormOn α) : nfToQ (nfMulOn p q) = mulOn (nfToQ p) (nfToQ q) := by
  cases p with
  | zero => exact (zeroOn_mulOn _).symm
  | pair u v =>
    cases q with
    | zero => exact (mulOn_zeroOn _).symm
    | pair x y =>
      show nfToQ (match pcmpOn v x with
        | PCmpOn.ext z => NormalFormOn.pair (appL u z) y
        | PCmpOn.ret z => NormalFormOn.pair u (appL y z)
        | PCmpOn.incomp => NormalFormOn.zero) = mulOn (nfOn u v) (nfOn x y)
      rw [nf_mul_reassoc, bwd_fwd_pcmpOn]
      cases pcmpOn v x with
      | ext z => exact (nf_mul_fwd u y z).symm
      | ret z => exact (nf_mul_bwd u y z).symm
      | incomp => exact (nf_mul_zero u y).symm

/-- **N6 / N3**: the normalizer is correct — every raw expression is related to the raw normal
form computed by `normalizeOn`. -/
theorem normalizeOn_correct (t : RawTermOn α) : mk t = nfToQ (normalizeOn t) := by
  induction t with
  | zero => rfl
  | one => exact oneOn_eq_nfOn
  | fwd x => exact fwdOn_eq_nfOn x
  | bwd x => exact bwdOn_eq_nfOn x
  | mul t u iht ihu =>
    show mulOn (mk t) (mk u) = nfToQ (nfMulOn (normalizeOn t) (normalizeOn u))
    rw [nfToQ_nfMulOn, iht, ihu]

theorem normalizeOn_rel (t : RawTermOn α) : PresentedRelOn t (nfToRaw (normalizeOn t)) :=
  (mk_eq_iff _ _).mp ((normalizeOn_correct t).trans (mk_nfToRaw _).symm)

/-- **N3 soundness**: related expressions have the same computed normal form. -/
theorem normalizeOn_sound {t u : RawTermOn α} (h : PresentedRelOn t u) :
    normalizeOn t = normalizeOn u :=
  nfToQ_injective (by rw [← normalizeOn_correct, ← normalizeOn_correct]; exact mk_sound h)

/-- **N7**: the word problem — two raw expressions are related iff their computed normal forms
coincide. -/
theorem word_problem_on (t u : RawTermOn α) : PresentedRelOn t u ↔ normalizeOn t = normalizeOn u :=
  ⟨normalizeOn_sound, fun h => (mk_eq_iff t u).mp
    (by rw [normalizeOn_correct, normalizeOn_correct, h])⟩

/-- **N7**: the presentation relation is decidable (explicit `DecidableEq α`). -/
instance decPresentedRelOn (t u : RawTermOn α) : Decidable (PresentedRelOn t u) :=
  decidable_of_iff _ (word_problem_on t u).symm

/-- **N7**: equality in the presented algebra is decidable (explicit `DecidableEq α`). -/
instance decEqPresentedOn : DecidableEq (PresentedOn α) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun t u => decidable_of_iff _ (mk_eq_iff t u).symm

/-- **N1** (computational form): every element is zero or a normal form, with the normal form
computed. -/
theorem nf_exists (p : PresentedOn α) : IsNFOn p := by
  induction p using ind with
  | h t =>
    rw [normalizeOn_correct]
    cases normalizeOn t with
    | zero => exact Or.inl rfl
    | pair u v => exact Or.inr ⟨u, v, rfl⟩

/-- **N4 completeness** (explicit `DecidableEq α`). -/
theorem completeness_on (t u : RawTermOn α) : PresentedRelOn t u ↔ relEvalOn t = relEvalOn u :=
  completeness_of_dec (fun x y => if h : x = y then Or.inl h else Or.inr h) t u

end Correctness

end PresentedOn

end LocalStar

end
