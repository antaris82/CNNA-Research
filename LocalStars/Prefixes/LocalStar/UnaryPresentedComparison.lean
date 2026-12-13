module

public import LocalStar.UnaryUniversalProperty
public import LocalStar.GenericPrefixComparison

@[expose] public section

/-!
# Task 29 — the singleton alphabet `UnitChild`, `FullDomain(PresentedOn UnitChild) ≅ TreeN`

Source dependencies: the unary universal property (`LocalStar.UnaryUniversalProperty`) and the
generic hierarchy with its Task 28 comparison (`LocalStar.GenericPrefixComparison`).

What is definitional, what is an isomorphism, what depends on the quotient:

* **definitional**: `TreeN = UnaryPath = List UnitChild = Word UnitChild` (`treeN_eq_word`), so
  `treeNToFD := wordFD` needs no conversion of carriers, and on unary words `appL` is `+`
  (`WordAlg.unary_appL_eq_add`, a propositional equality proved by induction);
* **isomorphism, depending on the quotient**: `FDOn UnitChild ≅ (TreeN, +, zero)`
  (`fd_unary_iso`); the inverse `fdToTreeN` is computed by the generic normalizer;
* **consequence of universal properties**: freeness of `FDOn UnitChild` on the one generator
  (`fd_unary_free`), obtained from `treeNLift` (U1–U5) by transport along `fd_unary_iso`;
* **compatibility with Task 28** (`unary_length_compat`): along the alphabet bijection
  `UnitChild ≃ Child one` and the comparison `genToPres`, `fdToTreeN` is the intrinsic length
  `PresentedPrefix.lenQ` of `PresentedPrefix.unary_length_iso`.

No natural-number type is constructed: both sides are built from `UnitChild`, so the isomorphism is
**not** an independent construction of `TreeN`.
-/

open ListOps

namespace LocalStar

namespace UnaryPresented

open PresentedOn UnaryUniversal

/-- Decidable equality of the one-letter alphabet (every two letters are equal). -/
instance decEqUnitChild : DecidableEq UnitChild := fun a c => isTrue (UnitChild.eq a c)

/-- The carriers coincide definitionally. -/
theorem treeN_eq_word : TreeN = Word UnitChild := rfl

/-- `TreeN → FDOn UnitChild` (a unary path *is* a word over `UnitChild`). -/
def treeNToFD (n : TreeN) : FDOn UnitChild := wordFD n

/-- `FDOn UnitChild → TreeN` (computed by the generic normalizer). -/
def fdToTreeN (x : FDOn UnitChild) : TreeN := fdWord x

/-- The generator of the singleton full-domain monoid. -/
def genFD : FDOn UnitChild := wordFD [UnitChild.only]

theorem treeNToFD_add (p q : TreeN) : treeNToFD (p + q) = mulFDOn (treeNToFD p) (treeNToFD q) := by
  rw [← WordAlg.unary_appL_eq_add]; exact wordFD_appL p q

/-- **M14 / Case B: `FullDomain(PresentedOn UnitChild) ≅ (TreeN, +, zero)`** as monoids, with
explicit inverse maps; the generator corresponds to `one`. -/
theorem fd_unary_iso :
    (∀ n : TreeN, fdToTreeN (treeNToFD n) = n) ∧ (∀ x : FDOn UnitChild, treeNToFD (fdToTreeN x) = x) ∧
    treeNToFD TreeN.zero = oneFDOn ∧
    (∀ p q : TreeN, treeNToFD (p + q) = mulFDOn (treeNToFD p) (treeNToFD q)) ∧
    treeNToFD TreeN.one = genFD :=
  ⟨fdWord_wordFD, wordFD_fdWord, rfl, treeNToFD_add, rfl⟩

theorem fdToTreeN_mul (x y : FDOn UnitChild) : fdToTreeN (mulFDOn x y) = fdToTreeN x + fdToTreeN y := by
  rw [← WordAlg.unary_appL_eq_add]; exact fdWord_mul x y

/-- **Case B: the singleton full-domain monoid is free on one generator**: for every monoid `M` and
`m : M` there is exactly one monoid homomorphism `FDOn UnitChild → M` sending `genFD` to `m`. -/
theorem fd_unary_free {M : Type} (N : WordAlg.MonoidData M) (m : M) :
    treeNLift N m (fdToTreeN oneFDOn) = N.unit ∧
    (∀ x y, treeNLift N m (fdToTreeN (mulFDOn x y)) =
      N.op (treeNLift N m (fdToTreeN x)) (treeNLift N m (fdToTreeN y))) ∧
    treeNLift N m (fdToTreeN genFD) = m ∧
    (∀ f : FDOn UnitChild → M, f oneFDOn = N.unit → (∀ x y, f (mulFDOn x y) = N.op (f x) (f y)) →
      f genFD = m → ∀ x, f x = treeNLift N m (fdToTreeN x)) := by
  refine ⟨rfl, fun x y => by rw [fdToTreeN_mul, treeNLift_add], treeNLift_one N m,
    fun f h0 hm hg x => ?_⟩
  have e := treeNLift_unique N m (fun n => f (treeNToFD n)) h0
    (fun p q => by show f (treeNToFD (p + q)) = _; rw [treeNToFD_add, hm]) hg (fdToTreeN x)
  rw [fd_unary_iso.2.1 x] at e
  exact e

/-- The singleton full-domain monoid is commutative. -/
theorem fd_unary_comm (x y : FDOn UnitChild) : mulFDOn x y = mulFDOn y x := by
  rw [← wordFD_fdWord x, ← wordFD_fdWord y, ← wordFD_appL, ← wordFD_appL,
    WordAlg.unary_appL_comm]

/-! ## Compatibility with `PresentedPrefix.unary_length_iso` (Task 28, `b = one`) -/

/-- The unique letter of `Child one`. -/
def childOne : Child TreeN.one := Child.first (TreeN.zero_lt_succ TreeN.zero)

/-- The alphabet bijection `UnitChild ≃ Child one`. -/
def unitEquiv : AlphaEquiv UnitChild (Child TreeN.one) :=
  ⟨fun _ => childOne, fun _ => UnitChild.only, fun a => (UnitChild.eq_only a).symm,
    fun c => (Child.one_unique c).symm⟩

theorem mapRawOn_fwdWordOn {α β : Type} (σ : α → β) :
    (u : Word α) → RawTermOn.mapRawOn σ (RawTermOn.fwdWordOn u) = RawTermOn.fwdWordOn (mapL σ u)
  | [] => rfl
  | x :: u => by
    show RawTermOn.mul (RawTermOn.fwd (σ x)) (RawTermOn.mapRawOn σ (RawTermOn.fwdWordOn u)) = _
    rw [mapRawOn_fwdWordOn σ u]; rfl

/-- The Task 28 full-domain element of `b = one` corresponding to `x`. -/
def unaryToFDQ (x : FDOn UnitChild) : PresentedPrefix.FDQ TreeN.one :=
  PresentedPrefix.wordQ (mapL unitEquiv.toFun (fdToTreeN x))

/-- `unaryToFDQ` is the generic algebra isomorphism `isoOfEquiv unitEquiv` followed by the
comparison `genToPres`. -/
theorem unaryToFDQ_val (x : FDOn UnitChild) :
    (unaryToFDQ x).val = GenericComparison.genToPres ((isoOfEquiv unitEquiv).toFun x.val) := by
  rw [← wordFD_fdWord x]
  show PresentedPrefix.fwdWordQ (mapL unitEquiv.toFun (fdWord (wordFD (fdWord x)))) =
    GenericComparison.genToPres (mk (RawTermOn.mapRawOn unitEquiv.toFun (RawTermOn.fwdWordOn (fdWord x))))
  rw [mapRawOn_fwdWordOn, fdWord_wordFD]
  exact (GenericComparison.genToPres_fwdWordQ _).symm

theorem depth_treeN : (n : TreeN) → Word.depth n = n
  | [] => rfl
  | c :: n => by
    show TreeN.succ (Word.depth n) = c :: n
    rw [depth_treeN n, UnitChild.eq_only c]
    rfl

/-- **Compatibility with `PresentedPrefix.unary_length_iso`**: the Task 28 intrinsic length of the
corresponding element is `fdToTreeN`, and the correspondence is multiplicative. -/
theorem unary_length_compat :
    (∀ x : FDOn UnitChild, PresentedPrefix.lenQ (unaryToFDQ x) = fdToTreeN x) ∧
    (∀ x y : FDOn UnitChild, unaryToFDQ (mulFDOn x y) =
      PresentedPrefix.mulFDQ (unaryToFDQ x) (unaryToFDQ y)) ∧
    unaryToFDQ oneFDOn = PresentedPrefix.oneFDQ := by
  refine ⟨fun x => ?_, fun x y => ?_, rfl⟩
  · show Word.depth (PresentedPrefix.qWord (PresentedPrefix.wordQ _)) = _
    rw [PresentedPrefix.qWord_wordQ, WordAlg.depth_mapL, depth_treeN]
  · apply PresentedPrefix.FDQ.ext
    show PresentedPrefix.fwdWordQ (mapL unitEquiv.toFun (fdWord (mulFDOn x y))) =
      PresentedPrefix.mulQ (PresentedPrefix.fwdWordQ (mapL unitEquiv.toFun (fdWord x)))
        (PresentedPrefix.fwdWordQ (mapL unitEquiv.toFun (fdWord y)))
    rw [fdWord_mul, mapL_appL, PresentedPrefix.fwdWordQ_appL]

end UnaryPresented

end LocalStar

end
