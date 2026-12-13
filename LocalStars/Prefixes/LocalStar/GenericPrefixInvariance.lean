module

public import LocalStar.GenericPrefixReconstruction

@[expose] public section

/-!
# Task 29 — generator-set invariance, automorphisms and the boundary cases

Source dependencies: the generic presentation, normal forms and reconstruction only.

* `AlgIsoOn α β`: a bijection `PresentedOn α → PresentedOn β` with explicit inverse that preserves
  multiplication (unit and zero preservation are *derived*, `AlgIsoOn.map_one`, `AlgIsoOn.map_zero`).
* `AlphaEquiv α β`: an alphabet bijection with explicit inverse (no cardinal type).
* `mapOn σ hσ`: the algebra map induced by an injective letter map; `isoOfEquiv`.
* Under explicit `[DecidableEq α]`, `[DecidableEq β]`: the induced generator map `genMap f`
  (`genMap_spec : f (S_x) = S_{genMap f x}`), **G1–G4** (`genMap_injective`, `genMap_surjective`,
  `genMap_symm_left/right`, `iso_determined`), `equivOfIso`, the classification
  `iso_classification : Nonempty (AlgIsoOn α β) ↔ Nonempty (AlphaEquiv α β)` and the
  automorphism classification `automorphism_classification` (**S1**).
* Boundary cases: empty alphabet (`empty_alphabet_two_elements`), two distinct generators
  (`two_generators_zero_product`, `two_generators_noncomm`, `incompatible_prefix_zero`).
  The singleton alphabet `UnitChild` is treated in `LocalStar.UnaryUniversalProperty`.
-/

open ListOps

namespace LocalStar

namespace PresentedOn

open RawTermOn

variable {α β γ : Type}

/-! ## Algebra isomorphisms and alphabet bijections -/

/-- A multiplicative bijection between two generic presented algebras, with explicit inverse. -/
structure AlgIsoOn (α β : Type) where
  toFun : PresentedOn α → PresentedOn β
  invFun : PresentedOn β → PresentedOn α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (mulOn x y) = mulOn (toFun x) (toFun y)

/-- An alphabet bijection with explicit inverse. -/
structure AlphaEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace AlgIsoOn

variable (f : AlgIsoOn α β)

theorem toFun_injective {x y : PresentedOn α} (h : f.toFun x = f.toFun y) : x = y := by
  rw [← f.left_inv x, ← f.left_inv y, h]

theorem invFun_mul (x y : PresentedOn β) : f.invFun (mulOn x y) = mulOn (f.invFun x) (f.invFun y) :=
  f.toFun_injective (by rw [f.right_inv, f.map_mul, f.right_inv, f.right_inv])

/-- The inverse isomorphism. -/
def symm : AlgIsoOn β α := ⟨f.invFun, f.toFun, f.right_inv, f.left_inv, f.invFun_mul⟩

/-- Unit preservation is a consequence of multiplicativity and bijectivity. -/
theorem map_one : f.toFun oneOn = oneOn := by
  have h : f.toFun oneOn = mulOn (f.toFun oneOn) (f.toFun (f.invFun oneOn)) := by
    rw [f.right_inv, mulOn_oneOn]
  rw [h, ← f.map_mul, oneOn_mulOn, f.right_inv]

/-- Zero preservation is a consequence of multiplicativity and bijectivity. -/
theorem map_zero : f.toFun zeroOn = zeroOn := by
  have h : f.toFun zeroOn = f.toFun (mulOn zeroOn (f.invFun zeroOn)) := by rw [zeroOn_mulOn]
  rw [h, f.map_mul, f.right_inv, mulOn_zeroOn]

theorem leftInv_map {x : PresentedOn α} (h : ∃ y, mulOn y x = oneOn) :
    ∃ y, mulOn y (f.toFun x) = oneOn := by
  obtain ⟨y, hy⟩ := h
  exact ⟨f.toFun y, by rw [← f.map_mul, hy, f.map_one]⟩

/-- Irreducible full-domain elements are preserved (propositional decidability on both alphabets). -/
theorem irred_map (hα : ∀ x y : α, x = y ∨ x ≠ y) (hβ : ∀ x y : β, x = y ∨ x ≠ y)
    {g : PresentedOn α} (hg : IsIrredOn g) : IsIrredOn (f.toFun g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨(fullDomain_iff_leftInv hβ _).mpr (f.leftInv_map ((fullDomain_iff_leftInv hα g).mp h1)),
    fun e => h2 ?_, fun p q hp hq he => ?_⟩
  · rw [← f.left_inv g, e]; exact f.symm.map_one
  · have hp' := (fullDomain_iff_leftInv hα _).mpr
      (f.symm.leftInv_map ((fullDomain_iff_leftInv hβ p).mp hp))
    have hq' := (fullDomain_iff_leftInv hα _).mpr
      (f.symm.leftInv_map ((fullDomain_iff_leftInv hβ q).mp hq))
    have hg' : g = mulOn (f.invFun p) (f.invFun q) := by
      rw [← f.invFun_mul, ← he, f.left_inv]
    rcases h3 _ _ hp' hq' hg' with e | e
    · exact Or.inl (by rw [← f.right_inv p, show f.invFun p = oneOn from e, f.map_one])
    · exact Or.inr (by rw [← f.right_inv q, show f.invFun q = oneOn from e, f.map_one])

end AlgIsoOn

/-! ## Algebra maps induced by letter maps -/

/-- The algebra map induced by an injective letter map. -/
def mapOn (σ : α → β) (hσ : ∀ x y, σ x = σ y → x = y) : PresentedOn α → PresentedOn β :=
  Quotient.lift (fun t => mk (mapRawOn σ t)) (fun _ _ h => mk_sound (mapRawOn_rel σ hσ h))

theorem mapOn_mk (σ : α → β) (hσ : ∀ x y, σ x = σ y → x = y) (t : RawTermOn α) :
    mapOn σ hσ (mk t) = mk (mapRawOn σ t) := rfl

theorem mapOn_mul (σ : α → β) (hσ : ∀ x y, σ x = σ y → x = y) (x y : PresentedOn α) :
    mapOn σ hσ (mulOn x y) = mulOn (mapOn σ hσ x) (mapOn σ hσ y) := by
  induction x using ind
  induction y using ind
  rfl

theorem mapOn_comp (σ : α → β) (hσ : ∀ x y, σ x = σ y → x = y) (τ : β → γ)
    (hτ : ∀ x y, τ x = τ y → x = y) (x : PresentedOn α) :
    mapOn τ hτ (mapOn σ hσ x) = mapOn (fun a => τ (σ a)) (fun a b h => hσ a b (hτ _ _ h)) x := by
  induction x using ind with
  | h t => exact congrArg mk (mapRawOn_comp σ τ t)

theorem mapOn_id_of (σ : α → α) (hσ : ∀ x y, σ x = σ y → x = y) (h : ∀ x, σ x = x)
    (x : PresentedOn α) : mapOn σ hσ x = x := by
  induction x using ind with
  | h t =>
    have e : σ = fun a => a := funext h
    show mk (mapRawOn σ t) = mk t
    rw [e, mapRawOn_id]

theorem equiv_toFun_injective (e : AlphaEquiv α β) (x y : α) (h : e.toFun x = e.toFun y) : x = y := by
  rw [← e.left_inv x, ← e.left_inv y, h]

theorem equiv_invFun_injective (e : AlphaEquiv α β) (x y : β) (h : e.invFun x = e.invFun y) : x = y := by
  rw [← e.right_inv x, ← e.right_inv y, h]

/-- **Converse direction**: every alphabet bijection induces an algebra isomorphism. -/
def isoOfEquiv (e : AlphaEquiv α β) : AlgIsoOn α β where
  toFun := mapOn e.toFun (equiv_toFun_injective e)
  invFun := mapOn e.invFun (equiv_invFun_injective e)
  left_inv := fun x => by rw [mapOn_comp]; exact mapOn_id_of _ _ e.left_inv x
  right_inv := fun y => by rw [mapOn_comp]; exact mapOn_id_of _ _ e.right_inv y
  map_mul := mapOn_mul _ _

theorem isoOfEquiv_fwdOn (e : AlphaEquiv α β) (x : α) :
    (isoOfEquiv e).toFun (fwdOn x) = fwdOn (e.toFun x) := rfl

theorem isoOfEquiv_bwdOn (e : AlphaEquiv α β) (x : α) :
    (isoOfEquiv e).toFun (bwdOn x) = bwdOn (e.toFun x) := rfl

/-! ## The backward generator is determined by the forward generator -/

/-- `R_x` is the **only** left inverse of `S_x` (propositional decidability). -/
theorem leftInv_fwdOn_unique (hd : ∀ x y : α, x = y ∨ x ≠ y) {x : α} {y : PresentedOn α}
    (h : mulOn y (fwdOn x) = oneOn) : y = bwdOn x := by
  have h1 : relOn (mulOn y (fwdOn x)) [] [] := by rw [h]; exact (rfl : ([] : Word α) = [])
  obtain ⟨m, hm, hy⟩ := (relOn_mulOn y (fwdOn x) [] []).mp h1
  have hm' : m = [x] := hm
  rw [hm'] at hy
  rcases nf_exists_of_dec hd y with hz | ⟨u, v, hn⟩
  · rw [hz] at hy; exact hy.elim
  · rw [hn] at hy
    obtain ⟨w, h2, h3⟩ := (relOn_nfOn u v [x] []).mp hy
    obtain ⟨hu, hw⟩ := WordAlg.appL_eq_nil_both h3.symm
    rw [hw, appL_nil] at h2
    rw [hn, hu, ← h2, bwdOn_eq_nfOn]

/-! ## The induced generator map (explicit decidable equality) -/

/-- The head letter of a nonempty word. -/
def headOf : (w : Word β) → w ≠ [] → β
  | a :: _, _ => a
  | [], h => absurd rfl h

theorem headOf_single (c : β) (h : [c] ≠ []) : headOf [c] h = c := rfl

theorem headOf_eq : (w : Word β) → (h : w ≠ []) → (c : β) → w = [c] → headOf w h = c
  | _ :: _, _, _, e => by injection e
  | [], h, _, _ => absurd rfl h

section Classification

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem decProp (δ : Type) [DecidableEq δ] : ∀ x y : δ, x = y ∨ x ≠ y :=
  fun x y => if h : x = y then Or.inl h else Or.inr h

theorem gen_image (f : AlgIsoOn α β) (x : α) : ∃ c : β, f.toFun (fwdOn x) = fwdOn c :=
  (irred_iff (decProp β) _).mp
    (f.irred_map (decProp α) (decProp β) ((irred_iff (decProp α) _).mpr ⟨x, rfl⟩))

theorem fwdPartOn_fwdOn (c : β) : fwdPartOn (fwdOn c) = [c] := by
  rw [← fwdWordQ_single]; exact fwdPartOn_fwdWordQ [c]

theorem gen_part_ne_nil (f : AlgIsoOn α β) (x : α) : fwdPartOn (f.toFun (fwdOn x)) ≠ [] := by
  obtain ⟨c, hc⟩ := gen_image f x
  rw [hc, fwdPartOn_fwdOn]
  exact fun h => nomatch h

/-- **The induced generator map** `α → β` of an algebra isomorphism. -/
def genMap (f : AlgIsoOn α β) (x : α) : β := headOf (fwdPartOn (f.toFun (fwdOn x))) (gen_part_ne_nil f x)

theorem genMap_spec (f : AlgIsoOn α β) (x : α) : f.toFun (fwdOn x) = fwdOn (genMap f x) := by
  obtain ⟨c, hc⟩ := gen_image f x
  have e : genMap f x = c := headOf_eq _ _ c (by rw [hc, fwdPartOn_fwdOn])
  rw [e, hc]

/-- Backward generators are mapped accordingly. -/
theorem genMap_bwd (f : AlgIsoOn α β) (x : α) : f.toFun (bwdOn x) = bwdOn (genMap f x) := by
  apply leftInv_fwdOn_unique (decProp β)
  rw [← genMap_spec, ← f.map_mul, bwdOn_fwdOn, f.map_one]

/-- **G3** (left): the inverse algebra isomorphism induces the inverse letter map. -/
theorem genMap_symm_left (f : AlgIsoOn α β) (x : α) : genMap f.symm (genMap f x) = x := by
  apply fwdOn_injective
  rw [← genMap_spec f.symm, ← genMap_spec f]
  exact f.left_inv _

/-- **G3** (right). -/
theorem genMap_symm_right (f : AlgIsoOn α β) (y : β) : genMap f (genMap f.symm y) = y := by
  apply fwdOn_injective
  rw [← genMap_spec f, ← genMap_spec f.symm]
  exact f.right_inv _

/-- **G1**: the generator map is injective. -/
theorem genMap_injective (f : AlgIsoOn α β) (x y : α) (h : genMap f x = genMap f y) : x = y := by
  rw [← genMap_symm_left f x, h, genMap_symm_left]

/-- **G2**: the generator map is surjective. -/
theorem genMap_surjective (f : AlgIsoOn α β) (y : β) : ∃ x, genMap f x = y :=
  ⟨genMap f.symm y, genMap_symm_right f y⟩

/-- **G4**: an algebra isomorphism is the map induced by its generator map. -/
theorem iso_determined (f : AlgIsoOn α β) (x : PresentedOn α) :
    f.toFun x = mapOn (genMap f) (genMap_injective f) x := by
  induction x using ind with
  | h t =>
    induction t with
    | zero => exact f.map_zero
    | one => exact f.map_one
    | fwd x => exact genMap_spec f x
    | bwd x => exact genMap_bwd f x
    | mul t u iht ihu =>
      show f.toFun (mulOn (mk t) (mk u)) =
        mulOn (mapOn (genMap f) (genMap_injective f) (mk t)) (mapOn (genMap f) (genMap_injective f) (mk u))
      rw [f.map_mul, iht, ihu]

/-- **G4** (determination): two isomorphisms with the same generator map coincide. -/
theorem iso_ext_of_genMap (f g : AlgIsoOn α β) (h : ∀ x, genMap f x = genMap g x)
    (x : PresentedOn α) : f.toFun x = g.toFun x := by
  rw [iso_determined f, iso_determined g]
  have e : genMap f = genMap g := funext h
  induction x using ind with
  | h t => show mk (mapRawOn (genMap f) t) = mk (mapRawOn (genMap g) t); rw [e]

/-- The alphabet bijection induced by an algebra isomorphism. -/
def equivOfIso (f : AlgIsoOn α β) : AlphaEquiv α β :=
  ⟨genMap f, genMap f.symm, genMap_symm_left f, genMap_symm_right f⟩

/-- `genMap` of the isomorphism induced by an alphabet bijection is that bijection. -/
theorem genMap_isoOfEquiv (e : AlphaEquiv α β) (x : α) : genMap (isoOfEquiv e) x = e.toFun x :=
  fwdOn_injective (genMap_spec (isoOfEquiv e) x).symm

/-- **M11: generator-set invariance**: `PresentedOn α ≅ PresentedOn β` iff `α ≃ β`. -/
theorem iso_classification : Nonempty (AlgIsoOn α β) ↔ Nonempty (AlphaEquiv α β) :=
  ⟨fun ⟨f⟩ => ⟨equivOfIso f⟩, fun ⟨e⟩ => ⟨isoOfEquiv e⟩⟩

/-- **S1: automorphism classification**: every automorphism of `PresentedOn α` is the map induced
by the generator permutation `equivOfIso f`, and that permutation is unique. -/
theorem automorphism_classification (f : AlgIsoOn α α) :
    (∀ x, f.toFun x = (isoOfEquiv (equivOfIso f)).toFun x) ∧
    (∀ e : AlphaEquiv α α, (∀ x, f.toFun x = (isoOfEquiv e).toFun x) → ∀ a, e.toFun a = genMap f a) :=
  ⟨fun x => iso_determined f x, fun e he a => by
    apply fwdOn_injective
    rw [← genMap_spec f, he]
    rfl⟩

end Classification

/-! ## Boundary cases -/

/-- **Case A** (empty alphabet): the presented algebra has exactly the two elements `zero ≠ one`. -/
theorem empty_alphabet_two_elements (h : α → False) :
    (∀ x : PresentedOn α, x = zeroOn ∨ x = oneOn) ∧ (zeroOn : PresentedOn α) ≠ oneOn := by
  refine ⟨fun x => ?_, zeroOn_ne_oneOn⟩
  induction x using ind with
  | h t =>
    induction t with
    | zero => exact Or.inl rfl
    | one => exact Or.inr rfl
    | fwd x => exact (h x).elim
    | bwd x => exact (h x).elim
    | mul t u iht ihu =>
      show mulOn (mk t) (mk u) = zeroOn ∨ mulOn (mk t) (mk u) = oneOn
      rcases iht with e | e <;> rw [e]
      · exact Or.inl (zeroOn_mulOn _)
      · rw [oneOn_mulOn]; exact ihu

/-- **Case C** (two distinct generators): a zero product of nonzero elements. -/
theorem two_generators_zero_product {x y : α} (h : x ≠ y) :
    mulOn (bwdOn x) (fwdOn y) = zeroOn ∧ bwdOn x ≠ zeroOn ∧ fwdOn y ≠ zeroOn :=
  ⟨bwdOn_fwdOn_ne h, by rw [bwdOn_eq_nfOn]; exact nfOn_ne_zeroOn _ _,
    by rw [fwdOn_eq_nfOn]; exact nfOn_ne_zeroOn _ _⟩

/-- **Case C**: incompatible prefixes produce zero products. -/
theorem incompatible_prefix_zero {x y : α} (h : x ≠ y) (v u : Word α) :
    mulOn (bwdWordQ (x :: v)) (fwdWordQ (y :: u)) = zeroOn :=
  bwd_fwd_clash h v u

/-- **Case C**: noncommutativity, both among forward generators and between `R_x` and `S_y`. -/
theorem two_generators_noncomm {x y : α} (h : x ≠ y) :
    mulOn (fwdOn x) (fwdOn y) ≠ mulOn (fwdOn y) (fwdOn x) ∧
    mulOn (bwdOn x) (fwdOn y) ≠ mulOn (fwdOn y) (bwdOn x) := by
  constructor
  · intro e
    rw [← fwdWordQ_single x, ← fwdWordQ_single y, ← fwdWordQ_appL, ← fwdWordQ_appL] at e
    have e2 := fwdWordQ_injective e
    injection e2 with e3 _
    exact h e3
  · intro e
    have hn : mulOn (fwdOn y) (bwdOn x) = nfOn [y] [x] := by
      rw [nfOn_eq, fwdWordQ_single, bwdWordQ_cons, bwdWordQ_nil, oneOn_mulOn]
    rw [bwdOn_fwdOn_ne h, hn] at e
    exact nfOn_ne_zeroOn _ _ e.symm

/-- The forward generators commute for an alphabet whose letters are all equal (e.g. `UnitChild`). -/
theorem trivial_alphabet_fwd_comm (h : ∀ x y : α, x = y) (u v : Word α) :
    mulOn (fwdWordQ u) (fwdWordQ v) = mulOn (fwdWordQ v) (fwdWordQ u) := by
  rw [← fwdWordQ_appL, ← fwdWordQ_appL, WordAlg.appL_comm_iff.mpr h]

end PresentedOn

end LocalStar

end
