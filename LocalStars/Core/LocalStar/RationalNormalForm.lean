module

public import TreeNumbers.RationalArityIndependence

@[expose] public section

/-!
# Task 16 — Part IV (items 15–16, question N03). A constructive canonical fraction representative

The Foundation provides no gcd, modulus or Euclidean division.  This module shows that the
existing intrinsic arithmetic (`TreeN` multiplication, decidable equality and order on `TreeN`,
`TreeZ` with decidable equality and cancellation) nevertheless suffices for a **constructive
canonical representative** of every rational value: the representative with the **least positive
denominator** in its `Frac.Eqv` class.

* Exact division by bounded search: `quotN n d` (`quotN_mul : quotN (k·d) d = k` for `d > 0`) and
  its signed version `quotZ` (`quotZ_mul`).
* A decidable admissibility test for denominators (`Adm`, `adm_iff_test`), invariant on classes
  (`adm_congr`).
* Bounded least search `firstTrue` (structural recursion, hence terminating) with its
  specification (`firstTrue_spec`, `firstTrue_le`).
* The normal form `nf : Frac → Frac` (input domain: all of `Frac`, i.e. numerator in `TreeZ`,
  positive denominator):
  `nf_eqv` (equivalent to the input), `nf_den_pos` (positive denominator), `nf_sound` and
  `nf_eq_iff` (equal exactly on `Frac.Eqv` classes), `nf_idem`, `nf_minimal` (least denominator
  in the class), `nf_unique` (the unique class member with least denominator).
* Descent to the rationals: `canonQ : TreeQ α → Frac` (`Quot.lift`, no choice), injective
  (`canonQ_injective`), a section of `ofF` (`ofF_canonQ`), and **independent of the alphabet**:
  it commutes with `TreeQ.transfer` (`canonQ_transfer`).

Not proved here: that the least-denominator representative is coprime in a gcd sense (no
divisibility theory is available in the source; this identification is OPEN).
-/

open TreeN (PathLT PathLE zero_lt_succ succ)
open TreeZ CSR CRing

namespace LocalStar
namespace RatNF

/-! ## Exact division in `TreeN` by bounded search -/

/-- Search the quotient `k ≤ B` with `k · d = n` (downwards from `B`). -/
def findQ (n d : TreeN) : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: m => if succ m * d = n then succ m else findQ n d m

/-- Exact quotient (meaningful when `d ∣ n`, `d > 0`). -/
def quotN (n d : TreeN) : TreeN := findQ n d n

theorem cons_eq_succ (c : UnitChild) (m : TreeN) : c :: m = succ m := by
  cases c
  rfl

theorem le_zero_eq {k : TreeN} (h : PathLE k TreeN.zero) : k = TreeN.zero := by
  cases h
  rfl

theorem findQ_spec (n : TreeN) {d : TreeN} (hd : PathLT TreeN.zero d) :
    ∀ (B k : TreeN), PathLE k B → k * d = n → findQ n d B = k
  | [], k, hk, _ => (le_zero_eq hk).symm
  | c :: m, k, hk, hkn => by
    show (if succ m * d = n then succ m else findQ n d m) = k
    by_cases e : succ m * d = n
    · rw [ite_eq_left e]
      exact TreeN.mul_right_cancel hd (e.trans hkn.symm)
    · rw [ite_eq_right e]
      apply findQ_spec n hd m k _ hkn
      rw [cons_eq_succ] at hk
      rcases TreeN.eq_or_lt_of_le hk with h | h
      · rw [h] at hkn
        exact absurd hkn e
      · exact TreeN.le_of_lt_succ h

theorem le_mul_pos (k : TreeN) {d : TreeN} (hd : PathLT TreeN.zero d) : PathLE k (k * d) := by
  obtain ⟨d', rfl⟩ := TreeN.pos_iff_succ hd
  rw [TreeN.mul_succ]
  exact TreeN.le_add k _

/-- **Exact division**: `quotN (k · d) d = k` for positive `d`. -/
theorem quotN_mul (k : TreeN) {d : TreeN} (hd : PathLT TreeN.zero d) : quotN (k * d) d = k :=
  findQ_spec (k * d) hd (k * d) k (le_mul_pos k hd) rfl

/-! ## Signed exact division -/

/-- Componentwise exact quotient of a normalized pair. -/
def quotZ (x : TreeZ) (d : TreeN) : TreeZ := mkZ (quotN x.pos d) (quotN x.neg d)

theorem normPair_of_normal {a b : TreeN} (h : a = TreeN.zero ∨ b = TreeN.zero) :
    TreeN.normPair a b = (a, b) := by
  rcases h with h | h
  · rw [h]
    rfl
  · rw [h]
    cases a with
    | nil => rfl
    | cons _ _ => rfl

theorem ofN_pos (d : TreeN) : (ofN d).pos = d := by
  show (TreeN.normPair d TreeN.zero).1 = d
  rw [normPair_of_normal (Or.inr rfl)]

theorem ofN_neg (d : TreeN) : (ofN d).neg = TreeN.zero := by
  show (TreeN.normPair d TreeN.zero).2 = TreeN.zero
  rw [normPair_of_normal (Or.inr rfl)]

theorem mul_ofN_mk (x : TreeZ) (d : TreeN) : x * ofN d = mkZ (x.pos * d) (x.neg * d) := by
  show mkZ (x.pos * (ofN d).pos + x.neg * (ofN d).neg) (x.pos * (ofN d).neg + x.neg * (ofN d).pos) = _
  rw [ofN_pos, ofN_neg, TreeN.mul_zero, TreeN.mul_zero, TreeN.add_zero, TreeN.zero_add]

theorem mul_ofN_parts (x : TreeZ) (d : TreeN) :
    (x * ofN d).pos = x.pos * d ∧ (x * ofN d).neg = x.neg * d := by
  have hn : x.pos * d = TreeN.zero ∨ x.neg * d = TreeN.zero := by
    rcases x.normal with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  rw [mul_ofN_mk]
  show (TreeN.normPair (x.pos * d) (x.neg * d)).1 = _ ∧ (TreeN.normPair (x.pos * d) (x.neg * d)).2 = _
  rw [normPair_of_normal hn]
  exact ⟨rfl, rfl⟩

/-- **Signed exact division**: `quotZ (x · d) d = x` for positive `d`. -/
theorem quotZ_mul (x : TreeZ) {d : TreeN} (hd : PathLT TreeN.zero d) : quotZ (x * ofN d) d = x := by
  unfold quotZ
  rw [(mul_ofN_parts x d).1, (mul_ofN_parts x d).2, quotN_mul _ hd, quotN_mul _ hd, mkZ_self]

/-! ## Admissible denominators -/

/-- `e` is an admissible (positive) denominator of the class of `f`. -/
def Adm (f : Frac) (e : TreeN) : Prop := e ≠ TreeN.zero ∧ ∃ a : TreeZ, a * ofN f.den = f.num * ofN e

/-- **Decidable test** for admissibility. -/
theorem adm_iff_test (f : Frac) (e : TreeN) :
    Adm f e ↔ e ≠ TreeN.zero ∧ quotZ (f.num * ofN e) f.den * ofN f.den = f.num * ofN e := by
  constructor
  · intro ⟨he, a, ha⟩
    refine ⟨he, ?_⟩
    rw [← ha, quotZ_mul a f.pos]
  · intro ⟨he, h⟩
    exact ⟨he, _, h⟩

instance (f : Frac) (e : TreeN) : Decidable (Adm f e) :=
  decidable_of_iff _ (adm_iff_test f e).symm

/-- Admissibility depends only on the class. -/
theorem adm_congr {f g : Frac} (h : Frac.Eqv f g) (e : TreeN) : Adm f e → Adm g e := by
  intro ⟨he, a, ha⟩
  refine ⟨he, a, ?_⟩
  have h1 : Frac.Eqv ⟨a, e, TreeN.pos_of_ne_zero he⟩ f := ha
  exact Frac.eqv_trans h1 h

theorem adm_den (f : Frac) : Adm f f.den := ⟨TreeN.ne_zero_of_pos f.pos, f.num, rfl⟩

/-! ## Bounded least search -/

/-- The least `k < n` with `P k`, or `n` if there is none (structural recursion on `n`). -/
def firstTrue (P : TreeN → Bool) : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: m =>
    if firstTrue P m = m then (if P m = true then m else succ m) else firstTrue P m

theorem firstTrue_spec (P : TreeN → Bool) : ∀ n : TreeN,
    PathLE (firstTrue P n) n ∧ (PathLT (firstTrue P n) n → P (firstTrue P n) = true) ∧
      ∀ k, PathLT k (firstTrue P n) → P k = false
  | [] => ⟨TreeN.zero_le _, fun h => absurd h (TreeN.lt_irrefl _),
      fun k h => absurd h (TreeN.not_lt_zero k)⟩
  | c :: m => by
    obtain ⟨A, B, C⟩ := firstTrue_spec P m
    rw [cons_eq_succ]
    show PathLE (if firstTrue P m = m then (if P m = true then m else succ m) else firstTrue P m) (succ m) ∧
      (PathLT (if firstTrue P m = m then (if P m = true then m else succ m) else firstTrue P m) (succ m) →
        P (if firstTrue P m = m then (if P m = true then m else succ m) else firstTrue P m) = true) ∧
      ∀ k, PathLT k (if firstTrue P m = m then (if P m = true then m else succ m) else firstTrue P m) →
        P k = false
    by_cases e : firstTrue P m = m
    · rw [ite_eq_left e]
      by_cases hp : P m = true
      · rw [ite_eq_left hp]
        refine ⟨TreeN.le_of_lt (TreeN.lt_succ_self m), fun _ => hp, fun k hk => C k ?_⟩
        rw [e]
        exact hk
      · rw [ite_eq_right hp]
        refine ⟨TreeN.le_refl _, fun h => absurd h (TreeN.lt_irrefl _), fun k hk => ?_⟩
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hk) with h | h
        · rw [h]
          cases hP : P m with
          | false => rfl
          | true => exact absurd hP hp
        · exact C k (by rw [e]; exact h)
    · rw [ite_eq_right e]
      have hlt : PathLT (firstTrue P m) m := by
        rcases TreeN.eq_or_lt_of_le A with h | h
        · exact absurd h e
        · exact h
      exact ⟨TreeN.le_of_lt (TreeN.lt_of_lt_of_le hlt (TreeN.le_of_lt (TreeN.lt_succ_self m))),
        fun _ => B hlt, C⟩

/-- The search result is below every `k` with `P k`. -/
theorem firstTrue_le (P : TreeN → Bool) (n : TreeN) {k : TreeN} (hk : P k = true) :
    PathLE (firstTrue P n) k :=
  TreeN.le_of_not_lt fun h => by
    rw [(firstTrue_spec P n).2.2 k h] at hk
    exact nomatch hk

/-- The search succeeds when some `k < n` satisfies `P`. -/
theorem firstTrue_true (P : TreeN → Bool) {n k : TreeN} (hk : P k = true) (hkn : PathLT k n) :
    P (firstTrue P n) = true :=
  (firstTrue_spec P n).2.1 (TreeN.lt_of_le_of_lt (firstTrue_le P n hk) hkn)

/-! ## The normal form -/

/-- The admissibility predicate as a Boolean function. -/
def admP (f : Frac) (e : TreeN) : Bool := decide (Adm f e)

/-- The least admissible denominator (searched below `den + 1`). -/
def nfDen (f : Frac) : TreeN := firstTrue (admP f) (succ f.den)

theorem admP_den (f : Frac) : admP f f.den = true := decide_eq_true (adm_den f)

theorem nfDen_adm (f : Frac) : Adm f (nfDen f) :=
  of_decide_eq_true (firstTrue_true (admP f) (admP_den f) (TreeN.lt_succ_self f.den))

/-- **The normal form**: least admissible denominator, numerator by exact division. -/
def nf (f : Frac) : Frac :=
  ⟨quotZ (f.num * ofN (nfDen f)) f.den, nfDen f, TreeN.pos_of_ne_zero (nfDen_adm f).1⟩

theorem nf_den (f : Frac) : (nf f).den = nfDen f := rfl

/-- The denominator of the normal form is positive. -/
theorem nf_den_pos (f : Frac) : PathLT TreeN.zero (nf f).den := (nf f).pos

/-- **The normal form is equivalent to its input.** -/
theorem nf_eqv (f : Frac) : Frac.Eqv (nf f) f :=
  ((adm_iff_test f (nfDen f)).mp (nfDen_adm f)).2

theorem admP_congr {f g : Frac} (h : Frac.Eqv f g) : admP f = admP g := by
  funext e
  show decide (Adm f e) = decide (Adm g e)
  exact decide_eq_decide.mpr ⟨adm_congr h e, adm_congr (Frac.eqv_symm h) e⟩

theorem nfDen_congr {f g : Frac} (h : Frac.Eqv f g) : nfDen f = nfDen g := by
  have hfg : admP f = admP g := admP_congr h
  apply TreeN.le_antisymm
  · apply firstTrue_le (admP f)
    rw [hfg]
    exact decide_eq_true (nfDen_adm g)
  · apply firstTrue_le (admP g)
    rw [← hfg]
    exact decide_eq_true (nfDen_adm f)

/-- Two equivalent fractions with the same denominator are equal. -/
theorem eq_of_eqv_den {f g : Frac} (h : Frac.Eqv f g) (hd : f.den = g.den) : f = g := by
  apply Frac.ext _ hd
  apply TreeZ.mul_right_cancel (Frac.dz_ne f)
  have e : f.num * ofN g.den = g.num * ofN f.den := h
  rw [← hd] at e
  exact e

/-- **Soundness**: equivalent fractions have the same normal form. -/
theorem nf_sound {f g : Frac} (h : Frac.Eqv f g) : nf f = nf g :=
  eq_of_eqv_den (Frac.eqv_trans (nf_eqv f) (Frac.eqv_trans h (Frac.eqv_symm (nf_eqv g))))
    (nfDen_congr h)

/-- **The normal form is a complete invariant of the class.** -/
theorem nf_eq_iff (f g : Frac) : nf f = nf g ↔ Frac.Eqv f g :=
  ⟨fun e => Frac.eqv_trans (Frac.eqv_symm (nf_eqv f))
      (Frac.eqv_trans (Frac.eqv_of_eq e) (nf_eqv g)),
   nf_sound⟩

theorem nf_idem (f : Frac) : nf (nf f) = nf f := nf_sound (nf_eqv f)

/-- **Minimality**: the normal form has the least denominator in the class. -/
theorem nf_minimal {f g : Frac} (h : Frac.Eqv g f) : PathLE (nf f).den g.den :=
  firstTrue_le (admP f) (succ f.den) (decide_eq_true ⟨TreeN.ne_zero_of_pos g.pos, g.num, h⟩)

/-- **Uniqueness**: a class member with least denominator is the normal form. -/
theorem nf_unique {f g : Frac} (h : Frac.Eqv g f)
    (hmin : ∀ g' : Frac, Frac.Eqv g' f → PathLE g.den g'.den) : g = nf f :=
  eq_of_eqv_den (Frac.eqv_trans h (Frac.eqv_symm (nf_eqv f)))
    (TreeN.le_antisymm (hmin (nf f) (nf_eqv f)) (nf_minimal h))

/-! ## Canonical representatives of rational values -/

section Rationals

variable {α β : Type}

/-- The canonical fraction of a rational value (descends through `TreeQ.mk` by `Quot.lift`). -/
def canonQ : TreeQ α → Frac :=
  Quot.lift (fun t => nf (TriplePath.toFrac t)) (fun _ _ h => nf_sound h)

theorem canonQ_mk (t : TriplePath α) : canonQ (TreeQ.mk t) = nf (TriplePath.toFrac t) := rfl

/-- **Injectivity**: the canonical fraction determines the rational value. -/
theorem canonQ_injective : Function.Injective (canonQ (α := α)) := by
  intro x y h
  induction x using TreeQ.ind_mk with
  | h t =>
    induction y using TreeQ.ind_mk with
    | h t' => exact TreeQ.sound ((nf_eq_iff _ _).mp h)

/-- The canonical fraction is a section of `ofF`. -/
theorem ofF_canonQ [TwoLetters α] (x : TreeQ α) : TreeQ.ofF (canonQ x) = x := by
  induction x using TreeQ.ind_mk with
  | h t =>
    rw [canonQ_mk, TreeQ.ofF_sound (nf_eqv _), ← TreeQ.mk_eq_ofF]

/-- **Alphabet independence**: the canonical fraction commutes with the arity transfer. -/
theorem canonQ_transfer [TwoLetters β] (x : TreeQ α) : canonQ (TreeQ.transfer α β x) = canonQ x := by
  induction x using TreeQ.ind_mk with
  | h t =>
    show nf (TriplePath.toFrac (TriplePath.ofFrac (α := β) (TriplePath.toFrac t))) =
      nf (TriplePath.toFrac t)
    rw [TriplePath.toFrac_ofFrac]

end Rationals

end RatNF
end LocalStar
end
