module

public import LocalStar.ScalarFreePrefix

@[expose] public section

/-!
# Task 27 — morphisms of `PrefixPartial` and generic rooted-relation tools

Source dependencies: only `LocalStar.ScalarFreePrefix` (hence only the primitive word
infrastructure).  No `QStar`, no operator or resistance module.

* `PIso b b'`: an **inverse-monoid isomorphism interface** consisting only of two mutually inverse
  maps of which the forward one preserves multiplication.  Preservation of the multiplication by
  the backward map (`PIso.bwd_mul`), of `zero` (`PIso.fwd_zero`), of `one` (`PIso.fwd_one`) and of
  the partial inverse (`PIso.fwd_invP`) are **derived**, not assumed: `zero` is the unique
  absorbing element, `one` the unique identity and `invP p` the unique inverse
  (`inverse_unique`).  `PIso.symm`, `PIso.trans`, `PIso.refl`.
* Generic tools for a rooted parent relation `P : α → α → Prop`: counted ancestry `Anc P x y n`
  (`n` parent steps from `x` down to `y`), nearest common ancestor `IsNCA`, tree distance `RDist`
  (sum of the two counted ancestries below the nearest common ancestor) and their transport along
  relation-preserving bijections (`anc_transport`, `isNCA_transport`, `rdist_transport`).
-/

open TreeN ListOps

namespace LocalStar

namespace PrefixPartial

variable {b : TreeN}

/-! ## The isomorphism interface -/

/-- An isomorphism `PrefixPartial b ≅ PrefixPartial b'`: mutually inverse maps, the forward map
multiplicative.  Nothing else is assumed. -/
structure PIso (b b' : TreeN) where
  fwd : PrefixPartial b → PrefixPartial b'
  bwd : PrefixPartial b' → PrefixPartial b
  bf : ∀ p, bwd (fwd p) = p
  fb : ∀ q, fwd (bwd q) = q
  mul : ∀ p q, fwd (mulP p q) = mulP (fwd p) (fwd q)

namespace PIso

variable {b' b'' : TreeN}

/-- The backward map is multiplicative (derived). -/
theorem bwd_mul (φ : PIso b b') (p q : PrefixPartial b') :
    φ.bwd (mulP p q) = mulP (φ.bwd p) (φ.bwd q) := by
  rw [← φ.bf (mulP (φ.bwd p) (φ.bwd q)), φ.mul, φ.fb, φ.fb]

theorem fwd_injective (φ : PIso b b') {p q : PrefixPartial b} (h : φ.fwd p = φ.fwd q) : p = q := by
  rw [← φ.bf p, h, φ.bf]

theorem bwd_injective (φ : PIso b b') {p q : PrefixPartial b'} (h : φ.bwd p = φ.bwd q) : p = q := by
  rw [← φ.fb p, h, φ.fb]

/-- The inverse isomorphism. -/
def symm (φ : PIso b b') : PIso b' b := ⟨φ.bwd, φ.fwd, φ.fb, φ.bf, φ.bwd_mul⟩

/-- The identity isomorphism. -/
def refl (b : TreeN) : PIso b b := ⟨fun p => p, fun p => p, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Composition. -/
def trans (φ : PIso b b') (ψ : PIso b' b'') : PIso b b'' :=
  ⟨fun p => ψ.fwd (φ.fwd p), fun r => φ.bwd (ψ.bwd r),
    fun p => by show φ.bwd (ψ.bwd (ψ.fwd (φ.fwd p))) = p; rw [ψ.bf, φ.bf],
    fun r => by show ψ.fwd (φ.fwd (φ.bwd (ψ.bwd r))) = r; rw [φ.fb, ψ.fb],
    fun p q => by show ψ.fwd (φ.fwd (mulP p q)) = _; rw [φ.mul, ψ.mul]⟩

/-- `zero` is preserved (derived: the unique two-sided absorbing element). -/
theorem fwd_zero (φ : PIso b b') : φ.fwd zero = zero := by
  have h : mulP (φ.fwd zero) zero = φ.fwd zero := by
    rw [← φ.fb zero, ← φ.mul, zero_mulP]
  rw [← h, mulP_zero]

theorem bwd_zero (φ : PIso b b') : φ.bwd zero = zero := φ.symm.fwd_zero

/-- `one` is preserved (derived: the unique identity). -/
theorem fwd_one (φ : PIso b b') : φ.fwd one = one := by
  have h : mulP one (φ.fwd one) = one := by
    rw [← φ.fb one, ← φ.mul, mulP_one]
  rw [← h, one_mulP]

theorem bwd_one (φ : PIso b b') : φ.bwd one = one := φ.symm.fwd_one

/-- The partial inverse is preserved (derived: uniqueness of inverses). -/
theorem fwd_invP (φ : PIso b b') (p : PrefixPartial b) : φ.fwd (invP p) = invP (φ.fwd p) := by
  apply inverse_unique
  · rw [← φ.mul, ← φ.mul, mulP_inv_mulP]
  · rw [← φ.mul, ← φ.mul, inv_mulP_inv]

theorem fwd_ne_zero (φ : PIso b b') {p : PrefixPartial b} (h : p ≠ zero) : φ.fwd p ≠ zero :=
  fun e => h (φ.fwd_injective (e.trans φ.fwd_zero.symm))

theorem fwd_ne_one (φ : PIso b b') {p : PrefixPartial b} (h : p ≠ one) : φ.fwd p ≠ one :=
  fun e => h (φ.fwd_injective (e.trans φ.fwd_one.symm))

theorem fwd_idem (φ : PIso b b') {p : PrefixPartial b} (h : IsIdem p) : IsIdem (φ.fwd p) := by
  show mulP (φ.fwd p) (φ.fwd p) = φ.fwd p
  rw [← φ.mul, h]

theorem fwd_idem_iff (φ : PIso b b') (p : PrefixPartial b) : IsIdem (φ.fwd p) ↔ IsIdem p :=
  ⟨fun h => by
    have h' := φ.symm.fwd_idem h
    rw [show φ.symm.fwd (φ.fwd p) = p from φ.bf p] at h'
    exact h', φ.fwd_idem⟩

end PIso

end PrefixPartial

/-! ## Generic rooted parent relations: counted ancestry, nearest common ancestor, distance -/

namespace RootedRel

variable {α β : Type}

/-- `Anc P x y n`: `y` is reached from `x` by exactly `n` parent-to-child steps of `P`. -/
inductive Anc (P : α → α → Prop) : α → α → TreeN → Prop
  | refl (x : α) : Anc P x x TreeN.zero
  | step {x y z : α} {n : TreeN} : Anc P x y n → P y z → Anc P x z (succ n)

/-- `x` is an ancestor of `y` (reflexive). -/
def IsAnc (P : α → α → Prop) (x y : α) : Prop := ∃ n, Anc P x y n

/-- `m` is a nearest common ancestor of `x` and `y`: a common ancestor below every common
ancestor. -/
def IsNCA (P : α → α → Prop) (m x y : α) : Prop :=
  IsAnc P m x ∧ IsAnc P m y ∧ ∀ m', IsAnc P m' x → IsAnc P m' y → IsAnc P m' m

/-- Tree distance: `n = k + k'` for the counted ancestries of `x` and `y` below a nearest common
ancestor. -/
def RDist (P : α → α → Prop) (x y : α) (n : TreeN) : Prop :=
  ∃ m k k', IsNCA P m x y ∧ Anc P m x k ∧ Anc P m y k' ∧ n = k + k'

theorem anc_single {P : α → α → Prop} {x y : α} (h : P x y) : Anc P x y TreeN.one :=
  Anc.step (Anc.refl x) h

/-- Forward transport of counted ancestry along a relation-preserving map. -/
theorem anc_map {P : α → α → Prop} {Q : β → β → Prop} (f : α → β)
    (hf : ∀ x y, P x y → Q (f x) (f y)) {x y : α} {n : TreeN} (h : Anc P x y n) :
    Anc Q (f x) (f y) n := by
  induction h with
  | refl => exact Anc.refl _
  | step _ hp ih => exact Anc.step ih (hf _ _ hp)

/-- Transport of counted ancestry along a bijection converting `P` into `Q` in both directions. -/
theorem anc_transport {P : α → α → Prop} {Q : β → β → Prop} (f : α → β) (g : β → α)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (hf : ∀ x y, P x y ↔ Q (f x) (f y))
    (x y : α) (n : TreeN) : Anc P x y n ↔ Anc Q (f x) (f y) n := by
  constructor
  · exact anc_map f (fun x y => (hf x y).mp)
  · intro h
    have hg : ∀ u v, Q u v → P (g u) (g v) := fun u v hq => by
      apply (hf (g u) (g v)).mpr
      rw [fg, fg]
      exact hq
    have h' := anc_map g hg h
    rw [gf, gf] at h'
    exact h'

theorem isAnc_transport {P : α → α → Prop} {Q : β → β → Prop} (f : α → β) (g : β → α)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (hf : ∀ x y, P x y ↔ Q (f x) (f y))
    (x y : α) : IsAnc P x y ↔ IsAnc Q (f x) (f y) :=
  ⟨fun ⟨n, h⟩ => ⟨n, (anc_transport f g gf fg hf x y n).mp h⟩,
    fun ⟨n, h⟩ => ⟨n, (anc_transport f g gf fg hf x y n).mpr h⟩⟩

theorem isNCA_transport {P : α → α → Prop} {Q : β → β → Prop} (f : α → β) (g : β → α)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (hf : ∀ x y, P x y ↔ Q (f x) (f y))
    (m x y : α) : IsNCA P m x y ↔ IsNCA Q (f m) (f x) (f y) := by
  have T := isAnc_transport f g gf fg hf
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨(T m x).mp h1, (T m y).mp h2, fun m' a1 a2 => ?_⟩
    rw [← fg m'] at a1 a2 ⊢
    exact (T (g m') m).mp (h3 (g m') ((T _ x).mpr a1) ((T _ y).mpr a2))
  · intro ⟨h1, h2, h3⟩
    exact ⟨(T m x).mpr h1, (T m y).mpr h2, fun m' a1 a2 =>
      (T m' m).mpr (h3 (f m') ((T m' x).mp a1) ((T m' y).mp a2))⟩

/-- **Transport of the tree distance** along a relation-preserving bijection. -/
theorem rdist_transport {P : α → α → Prop} {Q : β → β → Prop} (f : α → β) (g : β → α)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (hf : ∀ x y, P x y ↔ Q (f x) (f y))
    (x y : α) (n : TreeN) : RDist P x y n ↔ RDist Q (f x) (f y) n := by
  have A := anc_transport f g gf fg hf
  have N := isNCA_transport f g gf fg hf
  constructor
  · intro ⟨m, k, k', h1, h2, h3, h4⟩
    exact ⟨f m, k, k', (N m x y).mp h1, (A m x k).mp h2, (A m y k').mp h3, h4⟩
  · intro ⟨m, k, k', h1, h2, h3, h4⟩
    rw [← fg m] at h1 h2 h3
    exact ⟨g m, k, k', (N _ x y).mpr h1, (A _ x k).mpr h2, (A _ y k').mpr h3, h4⟩

end RootedRel

end LocalStar

end
