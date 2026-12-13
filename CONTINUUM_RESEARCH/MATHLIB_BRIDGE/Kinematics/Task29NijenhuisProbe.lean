import Kinematics.CompatibilityImports
import Kinematics.Task28LieHodge

/-!
# Task 29 — probe 3: the algebraic Nijenhuis condition, and normalization independence
(issue D, and the recheck of Task-28 probe C)

**Issue D.**  Task 28 proved that the transported Hodge operator `Task28.hodgeLie` on
`Lie(G_L)` satisfies `J² = −1` and the centroid identities `J⁅v,w⁆ = ⁅Jv,w⁆ = ⁅v,Jw⁆`, and
then listed *integrability* of the corresponding left-invariant almost complex structure as a
frontier ("no known obstruction, only missing formalization").

The audit finds that the **algebraic** half of that frontier is already closed by the
identities themselves: for a left-invariant almost complex structure the Nijenhuis tensor is
the Lie-algebra expression

`N(v,w) = ⁅Jv,Jw⁆ − J⁅Jv,w⁆ − J⁅v,Jw⁆ − ⁅v,w⁆`,

and `Task29.nijenhuis_eq_zero_of_centroid` shows that this vanishes identically for **any**
operator satisfying the two Task-28 identities — in particular for `hodgeLie`
(`Task29.hodgeLie_nijenhuis_zero`).  What remains of the frontier is therefore not an
algebraic condition at all: it is (i) the packaging of the left-invariant field as an almost
complex structure on the smooth manifold `G_L`, and (ii) the Newlander–Nirenberg step, both
`NOT_YET_FORMALIZED` here.

**Recheck of Task-28 probe C.**  `hodgeLie` is defined by conjugating `⋆` along the chained
equivalence, one factor of which carries the Task-26 tangent normalization `κ = 2`.
`Task29.conj_independent_of_scaling` shows that conjugation of a linear operator along a
linear equivalence is unchanged when the equivalence is rescaled by a constant, so
`hodgeLie` does **not** depend on that normalization.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Task29

open Task25 Task28

/-! ## The algebraic Nijenhuis tensor -/

/-- The Nijenhuis expression of an operator on a Lie ring; for a left-invariant almost
complex structure on a Lie group this is exactly the Nijenhuis tensor evaluated on
left-invariant fields. -/
def nijenhuis {L : Type*} [LieRing L] (J : L → L) (v w : L) : L :=
  ⁅J v, J w⁆ - J ⁅J v, w⁆ - J ⁅v, J w⁆ - ⁅v, w⁆

/-- **Issue D (central).**  Any operator on a Lie ring which squares to `−1` and lies in the
centroid of the bracket in both slots has identically vanishing Nijenhuis expression. -/
theorem nijenhuis_eq_zero_of_centroid {L : Type*} [LieRing L] (J : L → L)
    (hsq : ∀ v : L, J (J v) = -v)
    (hleft : ∀ v w : L, J ⁅v, w⁆ = ⁅J v, w⁆)
    (hright : ∀ v w : L, J ⁅v, w⁆ = ⁅v, J w⁆) (v w : L) :
    nijenhuis J v w = 0 := by
  have h1 : ⁅J v, J w⁆ = -⁅v, w⁆ := by
    rw [← hright (J v) w, ← hleft v w, hsq]
  have h2 : J ⁅J v, w⁆ = -⁅v, w⁆ := by
    rw [← hleft v w, hsq]
  have h3 : J ⁅v, J w⁆ = -⁅v, w⁆ := by
    rw [← hright v w, hsq]
  simp only [nijenhuis, h1, h2, h3]
  abel

/-- **Issue D, applied.**  The transported Hodge operator on `Lie(G_L)` has vanishing
Nijenhuis expression: the algebraic integrability condition is automatic. -/
theorem hodgeLie_nijenhuis_zero (v w : GroupLieAlgebra IGL GLc) :
    nijenhuis hodgeLie v w = 0 := by
  -- the same computation as `nijenhuis_eq_zero_of_centroid`, spelled out here because
  -- elaborating the generic lemma at this Lie algebra exceeds the instance budget
  have h1 : ⁅hodgeLie v, hodgeLie w⁆ = -⁅v, w⁆ := by
    rw [← hodgeLie_lie_right (hodgeLie v) w, ← hodgeLie_lie_left v w, hodgeLie_sq]
  have h2 : hodgeLie ⁅hodgeLie v, w⁆ = -⁅v, w⁆ := by
    rw [← hodgeLie_lie_left v w, hodgeLie_sq]
  have h3 : hodgeLie ⁅v, hodgeLie w⁆ = -⁅v, w⁆ := by
    rw [← hodgeLie_lie_right v w, hodgeLie_sq]
  rw [nijenhuis, h1, h2, h3]
  abel

/-! ## Independence of the transported operator from a scalar normalization -/

/-- **Recheck of Task-28 probe C.**  Conjugating a linear operator along a linear
equivalence does not change if the equivalence is rescaled by a scalar.  Hence the
transported complex structure is independent of the Task-26 tangent normalization. -/
theorem conj_independent_of_scaling {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e e' : V ≃ₗ[ℝ] W) (T : W →ₗ[ℝ] W) {c : ℝ}
    (h : ∀ v : V, e' v = c • e v) (v : V) :
    e'.symm (T (e' v)) = e.symm (T (e v)) := by
  have hT : T (e' v) = c • T (e v) := by rw [h v, map_smul]
  rw [hT, LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

/-- Packaged endpoint of probe 3: the transported complex structure of Task 28 satisfies the
algebraic integrability (Nijenhuis) condition identically, and the two Task-28 centroid
identities plus `J² = −1` are all that is used. -/
theorem task29_nijenhuis_vanishes :
    (∀ v w : GroupLieAlgebra IGL GLc, nijenhuis hodgeLie v w = 0) ∧
      (∀ v : GroupLieAlgebra IGL GLc, hodgeLie (hodgeLie v) = -v) :=
  ⟨hodgeLie_nijenhuis_zero, hodgeLie_sq⟩

end Task29
