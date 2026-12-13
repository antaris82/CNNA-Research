module

public import PrimitiveTree.FiniteWords

@[expose] public section

/-!
# Task 29 — generator-independent raw syntax

Source dependencies: only the Foundation list carrier `Word α` (`PrimitiveTree.FiniteWords`,
used **only** for the derived word builders `fwdWordOn` / `bwdWordOn`).  The generator alphabet is
an **arbitrary** type `α : Type`; no `TreeN`, no `Child b`, no `QStar`, no `PrefixPartial`, no
`GEnd`, no electrical operator and no decidability assumption on `α` enters this module.

* `RawTermOn α`: formal expressions built from `zero`, `one`, `fwd x`, `bwd x` (`x : α`) and the
  binary formal product `mul t u`.
* Word builders `fwdWordOn u` (`S(x :: u) = S_x S(u)`) and `bwdWordOn v` (`R(x :: v) = R(v) R_x`),
  the normal-form expression `nfTermOn u v = S(u) R(v)`, the formal inverse `invRawOn` and the
  letter-renaming map `mapRawOn` along an arbitrary function `α → β`.
* Raw distinctness (history and bracketing are retained by raw expressions).
-/

namespace LocalStar

/-- **Generic raw syntax**: formal expressions over an arbitrary generator type `α`. -/
inductive RawTermOn (α : Type) where
  | zero : RawTermOn α
  | one : RawTermOn α
  | fwd (x : α) : RawTermOn α
  | bwd (x : α) : RawTermOn α
  | mul (t u : RawTermOn α) : RawTermOn α

namespace RawTermOn

variable {α β γ : Type}

/-- The forward word expression `S(x :: u) = S_x · S(u)`, `S([]) = one`. -/
def fwdWordOn : Word α → RawTermOn α
  | [] => one
  | x :: u => mul (fwd x) (fwdWordOn u)

/-- The backward word expression `R(x :: v) = R(v) · R_x`, `R([]) = one`. -/
def bwdWordOn : Word α → RawTermOn α
  | [] => one
  | x :: v => mul (bwdWordOn v) (bwd x)

/-- The canonical normal-form expression `S(u) · R(v)`. -/
def nfTermOn (u v : Word α) : RawTermOn α := mul (fwdWordOn u) (bwdWordOn v)

/-- The formal inverse: an anti-involution exchanging forward and backward generators. -/
def invRawOn : RawTermOn α → RawTermOn α
  | zero => zero
  | one => one
  | fwd x => bwd x
  | bwd x => fwd x
  | mul t u => mul (invRawOn u) (invRawOn t)

theorem invRawOn_invRawOn : (t : RawTermOn α) → invRawOn (invRawOn t) = t
  | zero => rfl
  | one => rfl
  | fwd _ => rfl
  | bwd _ => rfl
  | mul t u => by
    show mul (invRawOn (invRawOn t)) (invRawOn (invRawOn u)) = mul t u
    rw [invRawOn_invRawOn t, invRawOn_invRawOn u]

/-- Renaming of the generator letters along an arbitrary map `σ : α → β`. -/
def mapRawOn (σ : α → β) : RawTermOn α → RawTermOn β
  | zero => zero
  | one => one
  | fwd x => fwd (σ x)
  | bwd x => bwd (σ x)
  | mul t u => mul (mapRawOn σ t) (mapRawOn σ u)

theorem mapRawOn_comp (σ : α → β) (τ : β → γ) :
    (t : RawTermOn α) → mapRawOn τ (mapRawOn σ t) = mapRawOn (fun x => τ (σ x)) t
  | zero => rfl
  | one => rfl
  | fwd _ => rfl
  | bwd _ => rfl
  | mul t u => by
    show mul (mapRawOn τ (mapRawOn σ t)) (mapRawOn τ (mapRawOn σ u)) = _
    rw [mapRawOn_comp σ τ t, mapRawOn_comp σ τ u]
    rfl

theorem mapRawOn_id : (t : RawTermOn α) → mapRawOn (fun x => x) t = t
  | zero => rfl
  | one => rfl
  | fwd _ => rfl
  | bwd _ => rfl
  | mul t u => by
    show mul (mapRawOn (fun x => x) t) (mapRawOn (fun x => x) u) = mul t u
    rw [mapRawOn_id t, mapRawOn_id u]

/-- Raw expressions keep history: the formal product `R_x S_x` is not the expression `one`. -/
theorem bwd_fwd_ne_one (x : α) : mul (bwd x) (fwd x) ≠ (one : RawTermOn α) := fun h => nomatch h

/-- No expression is a proper left factor of itself. -/
theorem ne_mul_left : (x y : RawTermOn α) → x ≠ mul x y
  | zero, _ => fun h => nomatch h
  | one, _ => fun h => nomatch h
  | fwd _, _ => fun h => nomatch h
  | bwd _, _ => fun h => nomatch h
  | mul a c, y => fun h => by
    injection h with e1 _
    exact ne_mul_left a c e1

/-- Raw expressions keep bracketing. -/
theorem bracketing_distinct (x y z : RawTermOn α) : mul (mul x y) z ≠ mul x (mul y z) :=
  fun e => by
    injection e with e1 _
    exact ne_mul_left x y e1.symm

end RawTermOn

end LocalStar

end
