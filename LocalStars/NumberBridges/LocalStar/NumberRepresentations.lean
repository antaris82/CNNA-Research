module

public import LocalStar.InformationFibers
public import LocalStar.WordStructure
public import TreeNumbers.RationalArityIndependence

@[expose] public section

/-!
# Task 15 — Part VI. Intrinsic number systems: representations, fibers, quotients

**`TreeN := UnaryPath`.**  Zero is the root word and successor is the generator action
(`zero_eq_root`, `succ_eq_gen`); addition **is** word concatenation (`add_eq_appL`); multiplication
and order are recursively defined from it (`mul_cons`, `pathLE_iff_isDesc`: the order is the
descendant relation of the unary tree); cancellation is reused (`TreeN.add_left_cancel`).

**`TreeZ` (normalized pairs, not a `Quot`).**  On raw pairs `TreeN × TreeN` the relation
`PairRel p q := p.1 + q.2 = q.1 + p.2` (`TreeN.PairEq`) is an equivalence (`pairRel_equivalence`).
The normalization `mkZP p := mkZ p.1 p.2` has fibers exactly `PairRel` (`mkZP_fiber`), the
explicit section `repZ x := (x.pos, x.neg)` (`mkZP_repZ`), and `repZ ∘ mkZP = normPair`
(`repZ_mkZP`) is an idempotent normalization (`normPair_idem`) whose values are the unique normal
representatives (`normPair_normal`, `TreeN.normal_unique`).  `TreeZ` is isomorphic to the kernel
quotient `Quot PairRel` by explicit mutually inverse maps (`zQuot_left`, `zQuot_right`).  The raw
pair is forgotten: `(1,1)` and `(0,0)` collide (`pair_collision`, CASE D), while the signed
difference `ofN p.1 − ofN p.2` is preserved (`mkZP_value`).

**Fractions and `TreeQ`.**  `ofF : Frac → TreeQ α` has fibers `Frac.Eqv`
(`ofF_fiber`) and identifies `1/1` with `2/2` (`frac_collision`).  The kernel quotient map
`TreeQ.mk : TriplePath α → TreeQ α` has fibers exactly `TriplePath.Rel` (`mk_fiber`, from the
existing `TreeQ.exact`/`TreeQ.sound`), is surjective (`mk_surjective`), and factors through the
fraction data: `mk = ofF ∘ toFrac` (`mk_eq_ofF_toFrac`, diagram).  For a two-letter alphabet two
distinct admissible triples represent the same class while having different first addresses and
different denominators (`triple_collision`, `triple_address_not_intrinsic`,
`triple_denom_not_intrinsic`, CASE E).  Rel-invariant observables descend through `Quot.lift`
(framework `Info.descend`).

**Alphabet dependence.**  Over the unary alphabet no admissible triple has numerator zero
(`unary_numer_ne_zero`) and there is no two-letter structure (`unary_not_twoLetters`); the
universal witness construction therefore really needs the two-letter hypothesis.  For two-letter
alphabets `TreeQ.transfer` is the identity on `TreeQ α` (`transfer_self`), composes
(`transfer_comp`), and depends only on the fraction data of a representative
(`transfer_mk`, `transfer_forgets_addresses`): field isomorphism, not address preservation.
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace NumRep

open Info WordAlg

/-! ## `TreeN` -/

theorem zero_eq_root : TreeN.zero = (Word.root : Word UnitChild) := rfl

theorem succ_eq_gen (n : TreeN) : TreeN.succ n = gen UnitChild.only n := rfl

theorem add_eq_appL (m n : TreeN) : m + n = appL m n := (unary_appL_eq_add m n).symm

theorem mul_cons (c : UnitChild) (m n : TreeN) : (c :: m) * n = n + m * n := rfl

/-- The order of `TreeN` is the descendant relation of the unary word tree. -/
theorem pathLE_iff_isDesc (m n : TreeN) : PathLE m n ↔ IsDesc m n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := TreeN.exists_of_le h
    exact ⟨k, by rw [hk, TreeN.add_comm, add_eq_appL]⟩
  · intro ⟨k, hk⟩
    rw [hk, ← add_eq_appL, TreeN.add_comm]
    exact TreeN.le_add m k

/-! ## `TreeZ`: raw pairs, normalization, quotient comparison -/

/-- The signed-difference relation on raw pairs. -/
def PairRel (p q : TreeN × TreeN) : Prop := PairEq p.1 p.2 q.1 q.2

theorem pairRel_equivalence : Equivalence PairRel :=
  ⟨fun p => pairEq_refl p.1 p.2, pairEq_symm, pairEq_trans⟩

/-- The normalization map from raw pairs. -/
def mkZP (p : TreeN × TreeN) : TreeZ := mkZ p.1 p.2

/-- The stored normalized pair of an integer. -/
def repZ (x : TreeZ) : TreeN × TreeN := (x.pos, x.neg)

/-- **Fibers of the normalization are exactly the signed-difference classes.** -/
theorem mkZP_fiber (p q : TreeN × TreeN) : FiberEq mkZP p q ↔ PairRel p q :=
  ⟨fun h => mkZ_exact h, fun h => mkZ_sound h⟩

theorem mkZP_repZ (x : TreeZ) : mkZP (repZ x) = x := mkZ_self x

theorem mkZP_surjective : Function.Surjective mkZP := surjective_of_rightInv mkZP_repZ

theorem repZ_injective : Function.Injective repZ := fun _ _ h =>
  TreeZ.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `repZ ∘ mkZP` is the Foundation normalization `normPair`. -/
theorem repZ_mkZP (p : TreeN × TreeN) : repZ (mkZP p) = normPair p.1 p.2 := rfl

theorem normPair_idem (m n : TreeN) :
    normPair (normPair m n).1 (normPair m n).2 = normPair m n := by
  have e := congrArg repZ (mkZP_repZ (mkZ m n))
  exact e

theorem normPair_rel (p : TreeN × TreeN) : PairRel (normPair p.1 p.2) p := normPair_pairEq p.1 p.2

/-- Equal values of normalization iff equal normal forms. -/
theorem mkZP_eq_iff_normPair (p q : TreeN × TreeN) :
    mkZP p = mkZP q ↔ normPair p.1 p.2 = normPair q.1 q.2 :=
  ⟨fun h => congrArg repZ h, fun h => repZ_injective h⟩

/-- The value observable: the signed difference is preserved. -/
theorem mkZP_value (p : TreeN × TreeN) : mkZP p = ofN p.1 + -ofN p.2 := mkZ_eq_sub p.1 p.2

/-- Translations by common unit steps stay in the fiber. -/
theorem pairRel_shift (p : TreeN × TreeN) (k : TreeN) : PairRel p (p.1 + k, p.2 + k) := by
  show p.1 + (p.2 + k) = p.1 + k + p.2
  rw [TreeN.add_assoc, TreeN.add_comm p.2 k]

/-- **CASE D**: the raw pair is not recovered: `(1,1)` and `(0,0)` have the same integer. -/
def pair_collision : Collision mkZP (fun p => p.1) :=
  ⟨(TreeN.one, TreeN.one), (TreeN.zero, TreeN.zero), rfl, fun h => nomatch h⟩

/-- The kernel quotient of raw pairs. -/
def ZQuot : Type := Quot PairRel

def zQuotToZ : ZQuot → TreeZ := Quot.lift mkZP (fun _ _ h => mkZ_sound h)

def zToZQuot (x : TreeZ) : ZQuot := Quot.mk _ (repZ x)

theorem zQuot_left (x : TreeZ) : zQuotToZ (zToZQuot x) = x := mkZ_self x

theorem zQuot_right (q : ZQuot) : zToZQuot (zQuotToZ q) = q := by
  induction q using Quot.ind with
  | mk p => exact Quot.sound (mkZ_pairEq p.1 p.2)

/-- Arithmetic is computed on representatives. -/
theorem mkZP_add (p q : TreeN × TreeN) : mkZP p + mkZP q = mkZP (p.1 + q.1, p.2 + q.2) :=
  add_mk p.1 p.2 q.1 q.2

/-- `TreeN → TreeZ` is an additive, multiplicative embedding. -/
theorem ofN_embedding :
    Function.Injective ofN ∧ (∀ m n, ofN (m + n) = ofN m + ofN n) ∧ ∀ m n, ofN (m * n) = ofN m * ofN n :=
  ⟨fun _ _ h => ofN_injective h, ofN_add, ofN_mul⟩

/-! ## Fractions and the rational quotient -/

/-- The fraction `2/2`. -/
def fracTwoTwo : Frac := ⟨ofN TreeN.two, TreeN.two, zero_lt_succ TreeN.one⟩

section TwoL

variable {α : Type} [TwoLetters α]

theorem ofF_fiber (f g : Frac) : FiberEq (TreeQ.ofF (α := α)) f g ↔ Frac.Eqv f g :=
  ⟨TreeQ.ofF_exact, TreeQ.ofF_sound⟩

/-- `1/1` and `2/2` are different raw fractions with the same rational value. -/
def frac_collision : Collision (TreeQ.ofF (α := α)) (fun f => f) :=
  ⟨Frac.one, fracTwoTwo, TreeQ.ofF_sound (by decide), fun h => nomatch congrArg Frac.den h⟩

end TwoL

section Triples

variable {α : Type}

/-- **Fibers of the rational quotient map are exactly `TriplePath.Rel`.** -/
theorem mk_fiber (t t' : TriplePath α) : FiberEq (TreeQ.mk (α := α)) t t' ↔ Rel t t' :=
  ⟨TreeQ.exact, TreeQ.sound⟩

theorem mk_surjective : Function.Surjective (TreeQ.mk (α := α)) := by
  intro x
  induction x using TreeQ.ind_mk with
  | h t => exact ⟨t, rfl⟩

/-- Rel-invariant observables descend to `TreeQ` through `Quot.lift`. -/
theorem descend_triple {Z : Type} {O : TriplePath α → Z} (h : ∀ t t', Rel t t' → O t = O t') :
    Factors (TreeQ.mk (α := α)) O := fun t t' e => h t t' (TreeQ.exact e)

/-- **Unary alphabet: no admissible triple represents zero.** -/
theorem unary_numer_ne_zero (t : TriplePath UnitChild) : numer t ≠ 𝟘 := by
  intro h
  have e : pathSum t.p1 = pathSum t.p2 := mkZ_eq_zero h
  exact t.ne12 (UnaryTree.count_unique e)

theorem unary_not_twoLetters (h : TwoLetters UnitChild) : False :=
  h.ne (UnitChild.eq _ _)

variable [TwoLetters α]

/-- The diagram `TriplePath → Frac → TreeQ` commutes. -/
theorem mk_eq_ofF_toFrac (t : TriplePath α) : TreeQ.mk t = TreeQ.ofF (toFrac t) := TreeQ.mk_eq_ofF t

/-- The explicit section of the fraction-data map. -/
theorem toFrac_section (f : Frac) : toFrac (ofFrac (α := α) f) = f := toFrac_ofFrac f

/-- Two witness triples representing `1/1` and `2/2`. -/
def tOne : TriplePath α := witness TreeN.one TreeN.zero TreeN.one (zero_lt_succ TreeN.zero)
def tTwo : TriplePath α := witness TreeN.two TreeN.zero TreeN.two (zero_lt_succ TreeN.one)

theorem tOne_tTwo_rel : Rel (tOne (α := α)) tTwo := by
  show numer (tOne (α := α)) * ofN (denom (tTwo (α := α))) =
    numer (tTwo (α := α)) * ofN (denom (tOne (α := α)))
  have hn1 : numer (tOne (α := α)) = mkZ TreeN.one TreeN.zero := by
    unfold tOne
    exact witness_numer TreeN.one TreeN.zero TreeN.one (zero_lt_succ TreeN.zero)
  have hn2 : numer (tTwo (α := α)) = mkZ TreeN.two TreeN.zero := by
    unfold tTwo
    exact witness_numer TreeN.two TreeN.zero TreeN.two (zero_lt_succ TreeN.one)
  have hd1 : denom (tOne (α := α)) = TreeN.one := by
    unfold tOne
    exact witness_denom TreeN.one TreeN.zero TreeN.one (zero_lt_succ TreeN.zero)
  have hd2 : denom (tTwo (α := α)) = TreeN.two := by
    unfold tTwo
    exact witness_denom TreeN.two TreeN.zero TreeN.two (zero_lt_succ TreeN.one)
  rw [hn1, hn2, hd1, hd2]
  decide

theorem tOne_tTwo_p1 : (tOne (α := α)).p1 ≠ (tTwo (α := α)).p1 := by
  intro h
  have e := congrArg pathSum h
  have e1 : pathSum (tOne (α := α)).p1 = wm TreeN.one TreeN.one := pathSum_wP1 _ _
  have e2 : pathSum (tTwo (α := α)).p1 = wm TreeN.two TreeN.two := pathSum_wP1 _ _
  rw [e1, e2] at e
  exact nomatch e

/-- **CASE E**: two admissible triples with the same rational class and different first
addresses. -/
def triple_collision : Collision (TreeQ.mk (α := α)) (fun t => t.p1) :=
  ⟨tOne, tTwo, TreeQ.sound tOne_tTwo_rel, tOne_tTwo_p1⟩

theorem triple_address_not_intrinsic : ¬ Factors (TreeQ.mk (α := α)) (fun t => t.p1) :=
  triple_collision.not_factors

/-- Unreduced denominators are not intrinsic to the rational class. -/
theorem triple_denom_not_intrinsic : ¬ Factors (TreeQ.mk (α := α)) denom := by
  refine Collision.not_factors ⟨tOne, tTwo, TreeQ.sound tOne_tTwo_rel, fun h => ?_⟩
  have e : denom (tOne (α := α)) = denom (tTwo (α := α)) := h
  have hd1 : denom (tOne (α := α)) = TreeN.one := by
    unfold tOne
    exact witness_denom TreeN.one TreeN.zero TreeN.one (zero_lt_succ TreeN.zero)
  have hd2 : denom (tTwo (α := α)) = TreeN.two := by
    unfold tTwo
    exact witness_denom TreeN.two TreeN.zero TreeN.two (zero_lt_succ TreeN.one)
  rw [hd1, hd2] at e
  exact nomatch e

/-! ## Arity independence: values, not addresses -/

variable {β γ : Type} [TwoLetters β] [TwoLetters γ]

omit [TwoLetters α] in
theorem transfer_mk (t : TriplePath α) : TreeQ.transfer α β (TreeQ.mk t) = TreeQ.ofF (toFrac t) := rfl

omit [TwoLetters α] in
/-- The transfer depends on a representative only through its fraction data. -/
theorem transfer_forgets_addresses {t t' : TriplePath α} (h : toFrac t = toFrac t') :
    TreeQ.transfer α β (TreeQ.mk t) = TreeQ.transfer α β (TreeQ.mk t') := by
  rw [transfer_mk, transfer_mk, h]

theorem transfer_self (x : TreeQ α) : TreeQ.transfer α α x = x := by
  induction x using TreeQ.ind_mk with
  | h t => rw [transfer_mk, ← TreeQ.mk_eq_ofF]

theorem transfer_comp (x : TreeQ α) :
    TreeQ.transfer β γ (TreeQ.transfer α β x) = TreeQ.transfer α γ x := by
  induction x using TreeQ.ind_ofF with
  | h f => rw [TreeQ.transfer_ofF, TreeQ.transfer_ofF, TreeQ.transfer_ofF]

end Triples

end NumRep
end LocalStar
end
