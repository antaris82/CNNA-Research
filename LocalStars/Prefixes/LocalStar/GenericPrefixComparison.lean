module

public import LocalStar.GenericPrefixInvariance
public import LocalStar.PresentedPrefixReconstruction

@[expose] public section

/-!
# Task 29 — specialization `α := Child b` and comparison with Task 28 / Task 27

Source dependencies: the generic presentation hierarchy and the accepted Task 28 modules
(`PresentedPrefixReconstruction`, which brings in `PresentedPrefixEquivalence`, `ScalarFreePrefix`
and the Task 27 tree).  No accepted declaration is changed.

* `rawToPrefix` / `rawOfPrefix`: constructor-by-constructor translation between
  `RawTermOn (Child b)` and `RawPrefixTerm b`, mutually inverse (`rawOfPrefix_rawToPrefix`,
  `rawToPrefix_rawOfPrefix`) and relation-preserving in both directions.
* `genToPres : PresentedOn (Child b) → PresentedPrefix b` and its inverse `presToGen`
  (**C1–C6**, `comparison_iso`).
* **C7** normal forms (`genToPres_nfOn`, `normalize_compat`), **C8** evaluation
  (`relOn_iff_act`: the generic relational model is the Task 26 partial action), **C9** universal
  properties (`liftOn_compat`).
* Reconstruction compatibility with Task 28 / Task 27 (`fd_compat`, `parent_compat`,
  `fdWord_compat`) and recovery of the arity theorem (`generic_arity_invariant`) and of the Task 28
  isomorphism notion (`toPresAlgIso`, `ofPresAlgIso`).
-/

open ListOps

namespace LocalStar

namespace GenericComparison

open RawTermOn RawPrefixTerm

variable {b : TreeN}

/-- Translation of generic raw expressions over `Child b` into Task 28 raw expressions. -/
def rawToPrefix : RawTermOn (Child b) → RawPrefixTerm b
  | RawTermOn.zero => RawPrefixTerm.zero
  | RawTermOn.one => RawPrefixTerm.one
  | RawTermOn.fwd c => RawPrefixTerm.fwd c
  | RawTermOn.bwd c => RawPrefixTerm.bwd c
  | RawTermOn.mul t u => RawPrefixTerm.mul (rawToPrefix t) (rawToPrefix u)

/-- Translation of Task 28 raw expressions into generic raw expressions over `Child b`. -/
def rawOfPrefix : RawPrefixTerm b → RawTermOn (Child b)
  | RawPrefixTerm.zero => RawTermOn.zero
  | RawPrefixTerm.one => RawTermOn.one
  | RawPrefixTerm.fwd c => RawTermOn.fwd c
  | RawPrefixTerm.bwd c => RawTermOn.bwd c
  | RawPrefixTerm.mul t u => RawTermOn.mul (rawOfPrefix t) (rawOfPrefix u)

theorem rawOfPrefix_rawToPrefix : (t : RawTermOn (Child b)) → rawOfPrefix (rawToPrefix t) = t
  | RawTermOn.zero => rfl
  | RawTermOn.one => rfl
  | RawTermOn.fwd _ => rfl
  | RawTermOn.bwd _ => rfl
  | RawTermOn.mul t u => by
    show RawTermOn.mul (rawOfPrefix (rawToPrefix t)) (rawOfPrefix (rawToPrefix u)) = _
    rw [rawOfPrefix_rawToPrefix t, rawOfPrefix_rawToPrefix u]

theorem rawToPrefix_rawOfPrefix : (t : RawPrefixTerm b) → rawToPrefix (rawOfPrefix t) = t
  | RawPrefixTerm.zero => rfl
  | RawPrefixTerm.one => rfl
  | RawPrefixTerm.fwd _ => rfl
  | RawPrefixTerm.bwd _ => rfl
  | RawPrefixTerm.mul t u => by
    show RawPrefixTerm.mul (rawToPrefix (rawOfPrefix t)) (rawToPrefix (rawOfPrefix u)) = _
    rw [rawToPrefix_rawOfPrefix t, rawToPrefix_rawOfPrefix u]

theorem rawToPrefix_rel {t u : RawTermOn (Child b)} (h : PresentedRelOn t u) :
    PresentedRel (rawToPrefix t) (rawToPrefix u) := by
  induction h with
  | step h =>
    cases h with
    | assoc x y z => exact PresentedRel.assoc' _ _ _
    | one_left x => exact PresentedRel.one_left' _
    | one_right x => exact PresentedRel.one_right' _
    | zero_left x => exact PresentedRel.zero_left' _
    | zero_right x => exact PresentedRel.zero_right' _
    | match_gen x => exact PresentedRel.match_gen' x
    | distinct_gen x y h => exact PresentedRel.distinct_gen' h
  | refl t => exact PresentedRel.refl _
  | symm _ ih => exact PresentedRel.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRel.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRel.mul_left _ ih
  | mul_right t _ ih => exact PresentedRel.mul_right _ ih

theorem rawOfPrefix_rel {t u : RawPrefixTerm b} (h : PresentedRel t u) :
    PresentedRelOn (rawOfPrefix t) (rawOfPrefix u) := by
  induction h with
  | step h =>
    cases h with
    | assoc x y z => exact PresentedRelOn.step (PresentedStepOn.assoc _ _ _)
    | one_left x => exact PresentedRelOn.step (PresentedStepOn.one_left _)
    | one_right x => exact PresentedRelOn.step (PresentedStepOn.one_right _)
    | zero_left x => exact PresentedRelOn.step (PresentedStepOn.zero_left _)
    | zero_right x => exact PresentedRelOn.step (PresentedStepOn.zero_right _)
    | match_gen x => exact PresentedRelOn.step (PresentedStepOn.match_gen x)
    | distinct_gen x y h => exact PresentedRelOn.step (PresentedStepOn.distinct_gen x y h)
  | refl t => exact PresentedRelOn.refl _
  | symm _ ih => exact PresentedRelOn.symm ih
  | trans _ _ ih1 ih2 => exact PresentedRelOn.trans ih1 ih2
  | mul_left u _ ih => exact PresentedRelOn.mul_left _ ih
  | mul_right t _ ih => exact PresentedRelOn.mul_right _ ih

/-- **The comparison map** `PresentedOn (Child b) → PresentedPrefix b`. -/
def genToPres : PresentedOn (Child b) → PresentedPrefix b :=
  Quotient.lift (fun t => PresentedPrefix.mk (rawToPrefix t))
    (fun _ _ h => PresentedPrefix.mk_sound (rawToPrefix_rel h))

/-- The inverse comparison map. -/
def presToGen : PresentedPrefix b → PresentedOn (Child b) :=
  Quotient.lift (fun t => PresentedOn.mk (rawOfPrefix t))
    (fun _ _ h => PresentedOn.mk_sound (rawOfPrefix_rel h))

theorem presToGen_genToPres (x : PresentedOn (Child b)) : presToGen (genToPres x) = x := by
  induction x using PresentedOn.ind with
  | h t => exact congrArg PresentedOn.mk (rawOfPrefix_rawToPrefix t)

theorem genToPres_presToGen (y : PresentedPrefix b) : genToPres (presToGen y) = y := by
  induction y using PresentedPrefix.ind with
  | h t => exact congrArg PresentedPrefix.mk (rawToPrefix_rawOfPrefix t)

theorem genToPres_mul (x y : PresentedOn (Child b)) :
    genToPres (PresentedOn.mulOn x y) = PresentedPrefix.mulQ (genToPres x) (genToPres y) := by
  induction x using PresentedOn.ind
  induction y using PresentedOn.ind
  rfl

theorem presToGen_mul (x y : PresentedPrefix b) :
    presToGen (PresentedPrefix.mulQ x y) = PresentedOn.mulOn (presToGen x) (presToGen y) := by
  induction x using PresentedPrefix.ind
  induction y using PresentedPrefix.ind
  rfl

/-- **C1–C6**: `PresentedOn (Child b) ≅ PresentedPrefix b` as monoids with zero, preserving the
forward and backward generators and the inverse operation. -/
theorem comparison_iso :
    (∀ c : Child b, genToPres (PresentedOn.fwdOn c) = PresentedPrefix.fwdQ c) ∧
    (∀ c : Child b, genToPres (PresentedOn.bwdOn c) = PresentedPrefix.bwdQ c) ∧
    genToPres (PresentedOn.zeroOn : PresentedOn (Child b)) = PresentedPrefix.zeroQ ∧
    genToPres (PresentedOn.oneOn : PresentedOn (Child b)) = PresentedPrefix.oneQ ∧
    (∀ x y : PresentedOn (Child b),
      genToPres (PresentedOn.mulOn x y) = PresentedPrefix.mulQ (genToPres x) (genToPres y)) ∧
    (∀ x : PresentedOn (Child b), presToGen (genToPres x) = x) ∧
    (∀ y : PresentedPrefix b, genToPres (presToGen y) = y) ∧
    (∀ x : PresentedOn (Child b), genToPres (PresentedOn.invOn x) = PresentedPrefix.invQ (genToPres x)) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, genToPres_mul, presToGen_genToPres, genToPres_presToGen,
    fun x => by
      induction x using PresentedOn.ind with
      | h t =>
        show PresentedPrefix.mk (rawToPrefix (invRawOn t)) = PresentedPrefix.mk (invRaw (rawToPrefix t))
        apply congrArg PresentedPrefix.mk
        induction t with
        | zero => rfl
        | one => rfl
        | fwd _ => rfl
        | bwd _ => rfl
        | mul t u iht ihu =>
          show RawPrefixTerm.mul (rawToPrefix (invRawOn u)) (rawToPrefix (invRawOn t)) =
            RawPrefixTerm.mul (invRaw (rawToPrefix u)) (invRaw (rawToPrefix t))
          rw [iht, ihu]⟩

/-! ## C7: normal forms -/

theorem rawToPrefix_fwdWordOn : (u : Word (Child b)) → rawToPrefix (fwdWordOn u) = fwdWord u
  | [] => rfl
  | c :: u => by
    show RawPrefixTerm.mul (RawPrefixTerm.fwd c) (rawToPrefix (fwdWordOn u)) = _
    rw [rawToPrefix_fwdWordOn u]; rfl

theorem rawToPrefix_bwdWordOn : (v : Word (Child b)) → rawToPrefix (bwdWordOn v) = bwdWord v
  | [] => rfl
  | c :: v => by
    show RawPrefixTerm.mul (rawToPrefix (bwdWordOn v)) (RawPrefixTerm.bwd c) = _
    rw [rawToPrefix_bwdWordOn v]; rfl

theorem genToPres_fwdWordQ (u : Word (Child b)) :
    genToPres (PresentedOn.fwdWordQ u) = PresentedPrefix.fwdWordQ u :=
  congrArg PresentedPrefix.mk (rawToPrefix_fwdWordOn u)

theorem genToPres_nfOn (u v : Word (Child b)) : genToPres (PresentedOn.nfOn u v) = PresentedPrefix.nfQ u v := by
  show PresentedPrefix.mk (RawPrefixTerm.mul (rawToPrefix (fwdWordOn u)) (rawToPrefix (bwdWordOn v))) = _
  rw [rawToPrefix_fwdWordOn, rawToPrefix_bwdWordOn]; rfl

/-- Normal-form data as Task 26 carrier elements. -/
def nfToPP : PresentedOn.NormalFormOn (Child b) → PrefixPartial b
  | PresentedOn.NormalFormOn.zero => PrefixPartial.zero
  | PresentedOn.NormalFormOn.pair u v => PrefixPartial.pair u v

theorem genToPres_nfToQ (p : PresentedOn.NormalFormOn (Child b)) :
    PresentedPrefix.evalPresented (genToPres (PresentedOn.nfToQ p)) = nfToPP p := by
  cases p with
  | zero => rfl
  | pair u v =>
    show PresentedPrefix.evalPresented (genToPres (PresentedOn.nfOn u v)) = _
    rw [genToPres_nfOn]; exact PresentedPrefix.evalPresented_nfQ u v

/-- **C7**: the generic normalizer computes the Task 28 semantic normal form. -/
theorem normalize_compat (t : RawTermOn (Child b)) :
    PresentedPrefix.evalRaw (rawToPrefix t) = nfToPP (PresentedOn.normalizeOn t) := by
  have h := genToPres_nfToQ (PresentedOn.normalizeOn t)
  rw [← PresentedOn.normalizeOn_correct] at h
  exact h

/-! ## C8: evaluation -/

/-- **C8**: the generic relational model is the Task 26 partial action of the compared element. -/
theorem relOn_iff_act (x : PresentedOn (Child b)) (a c : Word (Child b)) :
    PresentedOn.relOn x a c ↔ PrefixPartial.act (PresentedPrefix.evalPresented (genToPres x)) a = some c := by
  rcases PresentedOn.nf_exists x with hx | ⟨u, v, hx⟩
  · rw [hx]
    exact ⟨fun h => h.elim, fun h => nomatch h⟩
  · rw [hx, genToPres_nfOn, PresentedPrefix.evalPresented_nfQ, PresentedOn.relOn_nfOn,
      PrefixPartial.act_pair_some]

/-! ## C9: universal properties -/

/-- Task 26 polycyclic generators as generic generator data. -/
def toGensOn {M : Type} {N : PrefixPartial.MonoidZeroData M} (G : PrefixPartial.PolyGens M N b) :
    PresentedOn.PolyGensOn M N.mon (Child b) :=
  ⟨N.zero, N.zero_left, N.zero_right, G.s, G.r, G.rs_self, G.rs_ne⟩

/-- **C9**: the generic universal map is the Task 28 universal map composed with the comparison. -/
theorem liftOn_compat {M : Type} {N : PrefixPartial.MonoidZeroData M} (G : PrefixPartial.PolyGens M N b)
    (x : PresentedOn (Child b)) :
    PresentedOn.liftOn (toGensOn G) x = PresentedPrefix.presLift G (genToPres x) := by
  have H := PresentedPrefix.presLift_hom G
  refine (PresentedOn.liftOn_unique (toGensOn G) (fun y => PresentedPrefix.presLift G (genToPres y))
    H.1 H.2.1 (fun y z => ?_) H.2.2.2.1 H.2.2.2.2 x).symm
  show PresentedPrefix.presLift G (genToPres (PresentedOn.mulOn y z)) = _
  rw [genToPres_mul]; exact H.2.2.1 _ _

/-! ## Reconstruction compatibility (Task 28 / Task 27) -/

theorem fullDomain_compat (x : PresentedOn (Child b)) :
    PresentedOn.FullDomainOn x ↔ PresentedPrefix.FullDomainQ (genToPres x) := by
  constructor
  · intro h
    show PresentedPrefix.mulQ (PresentedPrefix.invQ (genToPres x)) (genToPres x) = PresentedPrefix.oneQ
    rw [← comparison_iso.2.2.2.2.2.2.2 x, ← genToPres_mul, h]; rfl
  · intro h
    show PresentedOn.mulOn (PresentedOn.invOn x) x = PresentedOn.oneOn
    have h2 : genToPres (PresentedOn.mulOn (PresentedOn.invOn x) x) = genToPres PresentedOn.oneOn := by
      rw [genToPres_mul, comparison_iso.2.2.2.2.2.2.2 x]; exact h
    rw [← presToGen_genToPres (PresentedOn.mulOn _ _), h2, presToGen_genToPres]

/-- The full-domain elements of the two algebras correspond. -/
def fdToFDQ (x : PresentedOn.FDOn (Child b)) : PresentedPrefix.FDQ b :=
  ⟨genToPres x.val, (fullDomain_compat x.val).mp x.property⟩

/-- **Compatibility of the word reconstructions**: `wordFD u` corresponds to `wordQ u`, and the
computed inverse `fdWord` is `qWord`. -/
theorem fd_compat (u : Word (Child b)) : fdToFDQ (PresentedOn.wordFD u) = PresentedPrefix.wordQ u :=
  PresentedPrefix.FDQ.ext (genToPres_fwdWordQ u)

theorem fdWord_compat (x : PresentedOn.FDOn (Child b)) :
    PresentedOn.fdWord x = PresentedPrefix.qWord (fdToFDQ x) := by
  rw [← PresentedOn.wordFD_fdWord x, fd_compat, PresentedPrefix.qWord_wordQ, PresentedOn.fdWord_wordFD]

/-- **Compatibility of the parent relations** with Task 28 (and, through `presTree_agrees`, with
the Task 27 reconstruction `ParentFDS`). -/
theorem parent_compat (u v : Word (Child b)) :
    PresentedOn.ParentFDOn (PresentedOn.wordFD u) (PresentedOn.wordFD v) ↔
      PresentedPrefix.ParentQS (PresentedPrefix.wordQ u) (PresentedPrefix.wordQ v) :=
  ((PresentedOn.fd_tree_iso.2.2.2 u v).symm).trans (PresentedPrefix.presTree_iso.2.2.2 u v)

theorem task27_compat (u v : Word (Child b)) :
    PresentedOn.ParentFDOn (PresentedOn.wordFD u) (PresentedOn.wordFD v) ↔
      PrefixPartial.ParentFDS (PrefixPartial.wordFD u) (PrefixPartial.wordFD v) := by
  rw [parent_compat, PresentedPrefix.presTree_agrees.2.2.2, PresentedPrefix.presTree_agrees.2.2.1,
    PresentedPrefix.presTree_agrees.2.2.1]

/-! ## Recovery of the finite-arity invariance -/

variable {b' : TreeN}

/-- A generic isomorphism over `Child b`, `Child b'` as a Task 28 isomorphism. -/
def toPresAlgIso (f : PresentedOn.AlgIsoOn (Child b) (Child b')) : PresentedPrefix.PresAlgIso b b' where
  fwd := fun x => genToPres (f.toFun (presToGen x))
  bwd := fun y => genToPres (f.invFun (presToGen y))
  bf := fun x => by rw [presToGen_genToPres, f.left_inv, genToPres_presToGen]
  fb := fun y => by rw [presToGen_genToPres, f.right_inv, genToPres_presToGen]
  mul := fun x y => by rw [presToGen_mul, f.map_mul, genToPres_mul]

/-- A Task 28 isomorphism as a generic isomorphism. -/
def ofPresAlgIso (ψ : PresentedPrefix.PresAlgIso b b') : PresentedOn.AlgIsoOn (Child b) (Child b') where
  toFun := fun x => presToGen (ψ.fwd (genToPres x))
  invFun := fun y => presToGen (ψ.bwd (genToPres y))
  left_inv := fun x => by rw [genToPres_presToGen, ψ.bf, presToGen_genToPres]
  right_inv := fun y => by rw [genToPres_presToGen, ψ.fb, presToGen_genToPres]
  map_mul := fun x y => by rw [genToPres_mul, ψ.mul, presToGen_mul]

/-- **Finite-arity recovery**: a generic algebra isomorphism `PresentedOn (Child b) ≅
PresentedOn (Child b')` forces `b = b'` (the Task 28 arity theorem). -/
theorem generic_arity_invariant (f : PresentedOn.AlgIsoOn (Child b) (Child b')) : b = b' :=
  PresentedPrefix.presented_arity_invariant (toPresAlgIso f)

/-- The generic classification specialized to `Child b`: an isomorphism of the Task 28 algebras
yields an explicit bijection `Child b ≃ Child b'`. -/
def childEquivOfPresAlgIso (ψ : PresentedPrefix.PresAlgIso b b') :
    PresentedOn.AlphaEquiv (Child b) (Child b') :=
  PresentedOn.equivOfIso (ofPresAlgIso ψ)

end GenericComparison

end LocalStar

end
