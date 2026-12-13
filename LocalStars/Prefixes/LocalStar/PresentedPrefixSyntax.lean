module

public import PrimitiveTree.FiniteWords
public import PrimitiveTree.FiniteChild

@[expose] public section

/-!
# Task 28 — independent raw syntax for the presented prefix algebra

Source dependencies: only the primitive generator alphabet `Child b` (`PrimitiveTree.FiniteChild`)
and the Foundation list carrier `Word` (`PrimitiveTree.FiniteWords`, used **only** for the derived
word-builders `fwdWord` / `bwdWord`, never as the carrier).  No `PrefixPartial`, no `QStar`, no
`FinPot`, no `GEnd`, no Laplace operator and no electrical response is imported.

* `RawPrefixTerm b`: formal expressions built from `zero`, `one`, `fwd c`, `bwd c` (`c : Child b`)
  and the binary formal product `mul t u`.  Its constructor tree is **syntactic data** (bracketed
  formal expressions), not the addressed vertex tree of Task 27.
* Word builders `fwdWord u` (`S(c :: u) = S_c S(u)`) and `bwdWord v` (`R(c :: v) = R(v) R_c`), the
  formal inverse `invRaw` (anti-involution exchanging `fwd` and `bwd`) and the letter-renaming map
  `mapRaw`.
* Raw distinctness: `mul (bwd c) (fwd c) ≠ one` and the two bracketings of a triple product are
  different raw expressions.
-/

namespace LocalStar

/-- **Raw presented syntax**: formal expressions over the generator alphabet `Child b`. -/
inductive RawPrefixTerm (b : TreeN) where
  | zero : RawPrefixTerm b
  | one : RawPrefixTerm b
  | fwd (c : Child b) : RawPrefixTerm b
  | bwd (c : Child b) : RawPrefixTerm b
  | mul (t u : RawPrefixTerm b) : RawPrefixTerm b

namespace RawPrefixTerm

variable {b b' : TreeN}

/-- The forward word expression `S(c :: u) = S_c · S(u)`, `S([]) = one`. -/
def fwdWord : Word (Child b) → RawPrefixTerm b
  | [] => one
  | c :: u => mul (fwd c) (fwdWord u)

/-- The backward word expression `R(c :: v) = R(v) · R_c`, `R([]) = one`. -/
def bwdWord : Word (Child b) → RawPrefixTerm b
  | [] => one
  | c :: v => mul (bwdWord v) (bwd c)

/-- The canonical normal-form expression `S(u) · R(v)`. -/
def nfTerm (u v : Word (Child b)) : RawPrefixTerm b := mul (fwdWord u) (bwdWord v)

/-- The formal inverse: an anti-involution exchanging forward and backward generators. -/
def invRaw : RawPrefixTerm b → RawPrefixTerm b
  | zero => zero
  | one => one
  | fwd c => bwd c
  | bwd c => fwd c
  | mul t u => mul (invRaw u) (invRaw t)

theorem invRaw_invRaw : (t : RawPrefixTerm b) → invRaw (invRaw t) = t
  | zero => rfl
  | one => rfl
  | fwd _ => rfl
  | bwd _ => rfl
  | mul t u => by
    show mul (invRaw (invRaw t)) (invRaw (invRaw u)) = mul t u
    rw [invRaw_invRaw t, invRaw_invRaw u]

/-- Renaming of the generator letters along `σ : Child b → Child b'`. -/
def mapRaw (σ : Child b → Child b') : RawPrefixTerm b → RawPrefixTerm b'
  | zero => zero
  | one => one
  | fwd c => fwd (σ c)
  | bwd c => bwd (σ c)
  | mul t u => mul (mapRaw σ t) (mapRaw σ u)

/-- Raw expressions keep history: the formal product `R_c S_c` is not the expression `one`. -/
theorem bwd_fwd_ne_one (c : Child b) : mul (bwd c) (fwd c) ≠ one := fun h => nomatch h

/-- No expression is a proper left factor of itself. -/
theorem ne_mul_left : (x y : RawPrefixTerm b) → x ≠ mul x y
  | zero, _ => fun h => nomatch h
  | one, _ => fun h => nomatch h
  | fwd _, _ => fun h => nomatch h
  | bwd _, _ => fun h => nomatch h
  | mul a c, y => fun h => by
    injection h with e1 _
    exact ne_mul_left a c e1

/-- Raw expressions keep bracketing: the two bracketings of every triple product are distinct
raw expressions. -/
theorem bracketing_distinct (x y z : RawPrefixTerm b) : mul (mul x y) z ≠ mul x (mul y z) :=
  fun e => by
    injection e with e1 _
    exact ne_mul_left x y e1.symm

theorem fwd_ne_bwd (c d : Child b) : fwd c ≠ bwd d := fun h => nomatch h

theorem fwd_injective {c d : Child b} (h : (fwd c : RawPrefixTerm b) = fwd d) : c = d := by
  injection h

end RawPrefixTerm

end LocalStar

end
