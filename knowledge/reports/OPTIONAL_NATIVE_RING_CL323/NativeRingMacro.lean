import Phase3_0212.NativeRingCertificate


/-!
Automatic selection of applications of the project certificate theorems.
No new scalar model is used. The output valuation grows from left to right.
The comparison of the two polynomial expressions is checked by reduction.
-/
namespace LocalStar.CNNA27.PathProof

open CSR CRing PolyId
variable {K : Type}
variable {s t u : List K} {x y : K} {a b : PE} {i : TreeN}

/-- The old atom list remains a prefix even after further insertions. -/
structure Ext (s t : List K) : Prop where
  tail : ∀ l, ∃ r, t ++ l = s ++ r

theorem same (s : List K) : Ext s s := ⟨fun l => ⟨l,rfl⟩⟩

theorem link (h : Ext s t) (g : Ext t u) : Ext s u := by
  constructor
  intro l
  obtain ⟨r, hr⟩ := g.tail l
  obtain ⟨p, hp⟩ := h.tail r
  exact ⟨p,hr.trans hp⟩

variable [CRing K]

/-- Starting at s, the expression a denotes x for every extension of t. -/
structure Val (s : List K) (x : K) (t : List K) (a : PE) : Prop where
  ext : Ext s t
  run : ∀ l, a.eval (lookup (t ++ l)) = x

theorem weakening (h : Val s x t a) (g : Ext t u) (l : List K) :
    a.eval (lookup (u ++ l)) = x := by
  obtain ⟨r, hr⟩ := g.tail l
  rw [hr]
  exact h.run r

theorem plus (h : Val s x t a) (g : Val t y u b) :
    Val s (x+y) u (.add a b) :=
  ⟨link h.ext g.ext, fun l => congr (congrArg HAdd.hAdd (weakening h g.ext l)) (g.run l)⟩

theorem times (h : Val s x t a) (g : Val t y u b) :
    Val s (x*y) u (.mul a b) :=
  ⟨link h.ext g.ext, fun l => congr (congrArg HMul.hMul (weakening h g.ext l)) (g.run l)⟩

theorem minus (h : Val s x t a) : Val s (-x) t (.neg a) :=
  ⟨h.ext, fun l => congrArg Neg.neg (h.run l)⟩

theorem zero : Val s (𝟘 : K) s .zero := ⟨same s, fun _ => rfl⟩
theorem one : Val s (𝟙 : K) s .one := ⟨same s, fun _ => rfl⟩
theorem first : Val (x::s) x (x::s) (.var TreeN.zero) :=
  ⟨same _,fun _ => rfl⟩

/-- Move through the valuation one TreeN step at a time. -/
theorem skip (h : Val s x t (.var i)) :
    Val (y::s) x (y::t) (.var (TreeN.succ i)) := by
  constructor
  · constructor
    intro l
    obtain ⟨r, hr⟩ := h.ext.tail l
    exact ⟨r,congrArg (List.cons y) hr⟩
  · exact h.run

theorem fresh : Val [] x [x] (.var TreeN.zero) :=
  ⟨⟨fun l => ⟨x::l, rfl⟩⟩,fun _ => rfl⟩

theorem finish (h : Val [] x t a) (g : Val t y u b)
    (ok : polyCheck a b = true) : x = y :=
  (weakening h g.ext []).symm.trans
    ((polyCheck_sound (lookup (u ++ [])) ok).trans (g.run []))

theorem finishFast (h : Val [] x t a) (g : Val t y u b)
    (ok : fastCheck a b = true) : x = y :=
  (weakening h g.ext []).symm.trans
    ((fast_sound (lookup (u ++ [])) ok).trans (g.run []))

-- Restrict unfolding so operations on a concrete quotient do not distract
-- unification from the commutative-ring expression.
macro "cnna_path_atoms" : tactic => `(tactic|
  (with_reducible repeat
    first
    | apply plus
    | apply times
    | apply minus
    | exact zero
    | exact one
    | exact PathProof.first
    | exact fresh
    | apply skip))

macro "cnna27_ring" : tactic => `(tactic|
  (apply finish
   cnna_path_atoms
   rfl))

macro "cnna27_ring_fast" : tactic => `(tactic|
  (apply finishFast
   cnna_path_atoms
   rfl))

end LocalStar.CNNA27.PathProof
