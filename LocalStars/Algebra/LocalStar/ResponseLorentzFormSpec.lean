module

public import LocalStar.ResponseLorentzDefect

@[expose] public section

/-!
# B1.2 — The invariant-form uniqueness problem, precise derived-only interface

This file introduces *no new number type*, no new response, and no axiom.
The carrier is the established `Op four`, representing bilinear forms by
symmetric matrices on the labelled five-vertex star.

IMPORTANT: `b12Target` is a proposition, NOT a proved theorem.
In particular, imposing `FullLie.DoubleZero G` is essential: without it,
the constant-mode form gives a second invariant symmetric form.

The existing B1.1 mixed operators are reused without modification.
The proof of `b12Target` is not included or claimed in this module.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

/-- Candidate Lorentz Gram operator on the four-dimensional DoubleZero carrier.
    In the longitudinal-transverse decomposition it has signs (+,−,−,−). -/
def b12RawForm : Op four := opSub Qfull Pfull

/-- Degenerate, constant-mode invariant form on the full five-vertex carrier.
    It vanishes on the DoubleZero (sum-zero) vector subspace. -/
def b12ConstantForm : Op four := fun _ _ => (𝟙 : QStar)

/-- Infinitesimal invariance equation for the *actual* B1.1 mixed singleton
    operators. Their symmetry identifies `KᵀG + GK = 0` with this formula. -/
def b12Invariant (G : Op four) : Prop :=
  ∀ i : Child four,
    opAdd (opMul (singletonMixed i) G)
          (opMul G (singletonMixed i)) = opZero

/-- A symmetric form restricted to the previously established DoubleZero
    operator carrier, satisfying the B1.2 infinitesimal invariance equations. -/
def b12Admissible (G : Op four) : Prop :=
  FullLie.DoubleZero G ∧ IsSymm G ∧ b12Invariant G

/-- Exact B1.2 target. Intentionally a proposition, not a theorem or axiom.
    A future proof must establish BOTH directions without extra hypotheses. -/
def b12Target : Prop :=
  ∀ G : Op four,
    b12Admissible G ↔
      ∃ c : QStar, G = opSmul c b12RawForm

/-- The proposed form is symmetric; this relies solely on the existing
    projectors and the certified B1.1 complement symmetry. -/
theorem b12RawForm_symm : IsSymm b12RawForm := by
  intro u w
  change Qfull u w + -Pfull u w = Qfull w u + -Pfull w u
  rw [qFull_symm u w, pFull_symm u w]

/-- The additional full-carrier constant mode is symmetric as well. -/
theorem b12ConstantForm_symm : IsSymm b12ConstantForm := by
  intro u w
  rfl

end PLie
end LocalStar
