import Kinematics.Task25GPSmooth

/-!
# Task 25 — Affine/Poincaré Branch I : intrinsic smooth affine-group closure

This module records the endpoint of Task 25 and checks that the smooth packaging agrees
canonically with the frozen algebraic packaging of the branch.

## Import closure

The intrinsic closure of this file is

```
Kinematics.Task10Base      (carrier 𝒮, N_𝒮, B_𝒮, 𝒞_𝒮, Task10.GLor)
Kinematics.Task10Causal    (CLe, CLt)
Kinematics.Task25AffineIntrinsicBase
Kinematics.Task25GLorTopology
Kinematics.Task25GLorCayley
Kinematics.Task25GLorSmooth
Kinematics.Task25GPSmooth
Mathlib
```

In particular it does **not** import `Task10Affine`, `Task10Compare`, `Task10LieCompare`,
`Task11Compare`, `Task11SL2`, any Clifford/spin/Hodge module, or any of Tasks 15–24, and it
mentions neither `Task10.PoincarePlus`, `Task10.gpMulEquivPoincare`, `Mink4.SO13Plus`, nor any
matrix realization.  The smooth structure is built exclusively from

* the canonical Mathlib instances of the finite-dimensional normed space `𝒮`
  (`CANONICAL_INSTANCE`);
* the intrinsic `B_𝒮`-adjoint `Task25.adj` and the intrinsic skew algebra
  `Task25.glAlg = ker (adj + id)`;
* the intrinsic Cayley transform `cay A = (1-A)⁻¹(1+A)`, whose image is shown to satisfy the
  three frozen defining conditions of `Task10.IsGLor` (norm preservation, preservation of the
  square cone via the time-orientation argument, determinant one).

## Status ledger

```text
Spin smooth manifold                  CANONICAL_INSTANCE
Translation Lie group                 CANONICAL_INSTANCE
Intrinsic GLor manifold               PROVED_INTRINSIC   (Task25.isManifoldGLc)
Intrinsic GLor Lie group              PROVED_INTRINSIC   (Task25.lieGroup_GLc)
GLor action on Spin smooth            PROVED_INTRINSIC   (Task25.contMDiff_glEval)
Intrinsic GP manifold                 CANONICAL_CONSTRUCTION (product manifold 𝒮 × G_L)
Intrinsic GP Lie group                PROVED_INTRINSIC   (Task25.GP25 LieGroup instance)
Joint affine action smooth            PROVED_INTRINSIC   (Task25.GP25.contMDiff_pact)
Fixed affine transformations diffeo   PROVED_INTRINSIC   (Task25.GP25.pactDiffeo)

AFFINE_POINCARE_SMOOTH_CLOSURE:       PROVED_INTRINSIC
```

The pre-existing algebraic comparison `Task10.GP ≃ PoincarePlus` remains
`STANDARD_IDENTIFICATION` and is **not** upgraded here.
-/

noncomputable section

open Task9

namespace Task25

/-! ## Agreement with the frozen algebraic packaging -/

/-- The smooth packaging `GP25 = 𝒮 × G_L` is canonically isomorphic, as a group, to the frozen
algebraic semidirect product `GP = T ⋊ G_L` of the branch. -/
def gp25MulEquivGP : GP25 ≃* GP where
  toFun p := ⟨Multiplicative.ofAdd (GP25.tr p), glEquivGLor (GP25.lin p)⟩
  invFun g := GP25.mk (Multiplicative.toAdd g.left) (glEquivGLor.symm g.right)
  left_inv p := by
    refine GP25.ext rfl ?_
    show glEquivGLor.symm (glEquivGLor (GP25.lin p)) = GP25.lin p
    rw [MulEquiv.symm_apply_apply]
  right_inv g := by
    refine SemidirectProduct.ext rfl ?_
    show glEquivGLor (glEquivGLor.symm g.right) = g.right
    rw [MulEquiv.apply_symm_apply]
  map_mul' p q := by
    refine SemidirectProduct.ext rfl ?_
    show glEquivGLor (GP25.lin p * GP25.lin q) = glEquivGLor (GP25.lin p) * glEquivGLor (GP25.lin q)
    rw [map_mul]

/-- **The smooth affine action is the frozen affine action.** -/
theorem pact_gp25MulEquivGP (p : GP25) (x : Spin) :
    pact (gp25MulEquivGP p) x = GP25.pact p x := rfl

/-! ## The Task-25 endpoint -/

/-- **`AFFINE_POINCARE_SMOOTH_CLOSURE`.**  The intrinsic affine group of the branch carries a
smooth Lie-group structure whose affine action on the carrier is jointly smooth, each element
acting by a diffeomorphism, and which is canonically the frozen algebraic affine group. -/
theorem affine_poincare_smooth_closure :
    (∀ p : GP25 × GP25, ContMDiffAt ((ISpin.prod IGL).prod (ISpin.prod IGL)) (ISpin.prod IGL) ⊤
        (fun z : GP25 × GP25 => z.1 * z.2) p)
      ∧ (∀ p : GP25, ContMDiffAt (ISpin.prod IGL) (ISpin.prod IGL) ⊤ (fun q : GP25 => q⁻¹) p)
      ∧ ContMDiff ((ISpin.prod IGL).prod ISpin) ISpin ⊤ (fun z : GP25 × Spin => GP25.pact z.1 z.2)
      ∧ (∀ p : GP25, ∃ Φ : Diffeomorph ISpin ISpin Spin Spin ⊤, ⇑Φ = GP25.pact p)
      ∧ (∀ p : GP25, ∀ x : Spin, pact (gp25MulEquivGP p) x = GP25.pact p x) :=
  ⟨fun p => GP25.contMDiff_mul_GP p, fun p => GP25.contMDiff_inv_GP p, GP25.contMDiff_pact,
    fun p => ⟨GP25.pactDiffeo p, rfl⟩, pact_gp25MulEquivGP⟩

end Task25

/-! ## Axiom audit of the Task-25 endpoints -/

#print axioms Task25.isManifoldGLc
#print axioms Task25.lieGroup_GLc
#print axioms Task25.contMDiff_glEval
#print axioms Task25.GP25.contMDiff_mul_GP
#print axioms Task25.GP25.contMDiff_inv_GP
#print axioms Task25.GP25.contMDiff_pact
#print axioms Task25.GP25.pactDiffeo
#print axioms Task25.gp25MulEquivGP
#print axioms Task25.affine_poincare_smooth_closure
