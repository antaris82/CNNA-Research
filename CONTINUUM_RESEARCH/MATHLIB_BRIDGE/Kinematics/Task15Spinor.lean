import Kinematics.CompatibilityImports
import Kinematics.Task15Maxwell
import Kinematics.Herm2

/-!
# Task 15, Stages VI–VII : the spinorial branch and the first-order operator

## What is a spinor field here?

Nothing in the frozen baseline picks out a module.  Accordingly the whole branch is
developed with the module and its Clifford action as an **explicit parameter**
(`CliffordAction S`): every statement below is quantified over that datum.  This is the
formal expression of the classification

```
Clifford module        : NOT determined by the algebra — representation-dependent input
Clifford action        : DERIVED once a module is chosen
first-order operator   : CANONICAL_CONSTRUCTION from (flat differential, Clifford action)
mass parameter         : NEW_INPUT_REQUIRED (no scale exists — see `dirac_mass_rescales`)
```

## What is constructed

* `CliffordAction S` — a module `S` with an `ℝ`-linear action `c` of the carrier satisfying
  the Clifford relation `c(v)² = N(v)·id`.  No gamma matrices are postulated.
* `weylAction` — a *concrete* such action on `S = ℂ² × ℂ²`, obtained from the frozen
  Hermitian identification `Task9`/`Herm2` (`sig`, `sigBar` are the two conjugate
  half-spinor actions and satisfy `σ(x)σ̄(x) = N(x)·1`).  Classification:
  `COMPARISON_ASSISTED` — it is built through the standard `Herm₂(ℂ)` model, exactly as the
  Task-9/Task-11 identifications are.  It shows the parameter is inhabited, i.e. the branch
  is not vacuous.
* `weyl_chirality` — the concrete module is `ℤ₂`-graded and the Clifford action is odd
  (anticommutes with the grading involution): the chiral decomposition exists on this
  module.  It is a property of the *chosen* module, not of the algebra alone.
* `diracOp` — the first-order operator `D = c(e₀)∂₀ - Σᵢ c(eᵢ)∂ᵢ` built from the flat
  differential and the Clifford action.  A mass term is *not* inserted.
* `dirac_dilation`, `dirac_massless_dilation`, `dirac_mass_rescales` — **the mass
  obstruction.**  Dilations `x ↦ l·x` (which the frozen baseline cannot break, see
  `Task15.cone_smul`, `Task15.causal_smul`, `Task15.dilation_changes_norm`) carry a solution
  of `Dψ = m·ψ` to a solution of `Dψ = (l·m)·ψ`.  The massless equation is preserved; a
  nonzero mass value is *not*: it is pure additional input with no provenance in the frozen
  data.
-/

noncomputable section

namespace Task15

open Task9 Task10 Matrix

/-! ## An abstract Clifford action -/

/-- A module with an action of the carrier satisfying the Clifford relation for the
intrinsic quadratic form `N`.  Both the module and the action are *inputs*. -/
structure CliffordAction (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] where
  /-- the action of a carrier vector -/
  act : Spin → (S →L[ℝ] S)
  act_add : ∀ x y : Spin, act (x + y) = act x + act y
  act_smul : ∀ (r : ℝ) (x : Spin), act (r • x) = r • act x
  act_sq : ∀ (x : Spin) (s : S), act x (act x s) = NS x • s

/-! ## A concrete Clifford action (comparison-assisted) -/

/-- The half-spinor action `σ(x)`, the Hermitian matrix of `x` in the frozen model. -/
def sig (x : Spin) : Herm2.M2 := Herm2.hMat x.1 (x.2 0) (x.2 1) (x.2 2)

/-- The conjugate half-spinor action `σ̄(x)`. -/
def sigBar (x : Spin) : Herm2.M2 := Herm2.hMat x.1 (-(x.2 0)) (-(x.2 1)) (-(x.2 2))

theorem sig_mul_sigBar (x : Spin) : sig x * sigBar x = ((NS x : ℝ) : ℂ) • (1 : Herm2.M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sig, sigBar, Herm2.hMat, Matrix.mul_apply, Fin.sum_univ_two, NS_def, sip,
      Complex.ext_iff, -Complex.ofReal_pow] <;> exact ⟨by ring, by ring⟩

theorem sigBar_mul_sig (x : Spin) : sigBar x * sig x = ((NS x : ℝ) : ℂ) • (1 : Herm2.M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sig, sigBar, Herm2.hMat, Matrix.mul_apply, Fin.sum_univ_two, NS_def, sip,
      Complex.ext_iff, -Complex.ofReal_pow] <;> exact ⟨by ring, by ring⟩

theorem sig_add (x y : Spin) : sig (x + y) = sig x + sig y := by
  simp only [sig, Prod.fst_add, Prod.snd_add, Pi.add_apply, Herm2.hMat_add]

theorem sigBar_add (x y : Spin) : sigBar (x + y) = sigBar x + sigBar y := by
  simp only [sigBar, Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add]
  rw [Herm2.hMat_add]

theorem sig_smul (r : ℝ) (x : Spin) : sig (r • x) = r • sig x := by
  simp only [sig, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Herm2.hMat_smul]

theorem sigBar_smul (r : ℝ) (x : Spin) : sigBar (r • x) = r • sigBar x := by
  simp only [sigBar, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [show -(r * x.2 0) = r * -(x.2 0) by ring, show -(r * x.2 1) = r * -(x.2 1) by ring,
    show -(r * x.2 2) = r * -(x.2 2) by ring, Herm2.hMat_smul]

/-- The concrete spinor module: a pair of two-component complex half-spinors. -/
abbrev WeylS : Type := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- The Clifford action on `WeylS`, exchanging the two half-spinor sectors. -/
def weylMap (x : Spin) : WeylS →ₗ[ℝ] WeylS where
  toFun p := (sig x *ᵥ p.2, sigBar x *ᵥ p.1)
  map_add' := by intro p q; simp [Matrix.mulVec_add]
  map_smul' := by
    intro r p
    simp [Matrix.mulVec_smul]

def weylAct (x : Spin) : WeylS →L[ℝ] WeylS := LinearMap.toContinuousLinearMap (weylMap x)

@[simp] theorem weylAct_apply (x : Spin) (p : WeylS) :
    weylAct x p = (sig x *ᵥ p.2, sigBar x *ᵥ p.1) := rfl

/-- **The parameter is inhabited.**  A Clifford action on `ℂ² × ℂ²` exists.  It is obtained
through the frozen Hermitian model, hence classified `COMPARISON_ASSISTED`. -/
def weylAction : CliffordAction WeylS where
  act := weylAct
  act_add := by
    intro x y
    apply ContinuousLinearMap.ext
    intro p
    simp [sig_add, sigBar_add, Matrix.add_mulVec]
  act_smul := by
    intro r x
    apply ContinuousLinearMap.ext
    intro p
    simp [sig_smul, sigBar_smul, Matrix.smul_mulVec]
  act_sq := by
    intro x p
    have h1 : sig x *ᵥ (sigBar x *ᵥ p.1) = NS x • p.1 := by
      rw [Matrix.mulVec_mulVec, sig_mul_sigBar, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Complex.coe_smul _ _
    have h2 : sigBar x *ᵥ (sig x *ᵥ p.2) = NS x • p.2 := by
      rw [Matrix.mulVec_mulVec, sigBar_mul_sig, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Complex.coe_smul _ _
    simp only [weylAct_apply]
    exact Prod.ext h1 h2

/-- The chirality involution of the concrete module. -/
def weylChi : WeylS →ₗ[ℝ] WeylS where
  toFun p := (p.1, -p.2)
  map_add' := by intro p q; simp; abel
  map_smul' := by intro r p; simp

/-- **Chirality.**  The Clifford action is odd for the grading of the concrete module: it
exchanges the two half-spinor sectors.  This is a property of the chosen module. -/
theorem weyl_chirality (x : Spin) (p : WeylS) :
    weylChi (weylAct x p) = -(weylAct x (weylChi p)) := by
  simp [weylChi, weylAct_apply, Matrix.mulVec_neg]

/-! ## The first-order operator -/

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- **The Dirac-type operator** `D = c(e₀)∂₀ - Σᵢ c(eᵢ)∂ᵢ`, built from the flat differential
and a Clifford action.  No mass parameter is inserted. -/
def diracOp (c : CliffordAction S) (psi : Spin → S) (x : Spin) : S :=
  c.act sOne (fderiv ℝ psi x sOne) - ∑ i : Fin 3, c.act (bvec i) (fderiv ℝ psi x (bvec i))

/-- The derivative of a dilated field. -/
theorem fderiv_dilate {psi : Spin → S} (hpsi : Differentiable ℝ psi) (l : ℝ) (x v : Spin) :
    fderiv ℝ (fun y => psi (l • y)) x v = l • fderiv ℝ psi (l • x) v := by
  have hg : HasFDerivAt (fun y : Spin => l • y) (l • ContinuousLinearMap.id ℝ Spin) x :=
    (l • ContinuousLinearMap.id ℝ Spin).hasFDerivAt
  have hc : HasFDerivAt (fun y => psi (l • y))
      ((fderiv ℝ psi (l • x)).comp (l • ContinuousLinearMap.id ℝ Spin)) x :=
    (hpsi (l • x)).hasFDerivAt.comp x hg
  rw [hc.fderiv]
  simp

/-- **Dilation covariance of the massless operator.** -/
theorem dirac_dilation (c : CliffordAction S) {psi : Spin → S} (hpsi : Differentiable ℝ psi)
    (l : ℝ) (x : Spin) :
    diracOp c (fun y => psi (l • y)) x = l • diracOp c psi (l • x) := by
  simp only [diracOp, fderiv_dilate hpsi, map_smul, smul_sub, Finset.smul_sum]

/-- The massless equation is preserved by dilations. -/
theorem dirac_massless_dilation (c : CliffordAction S) {psi : Spin → S}
    (hpsi : Differentiable ℝ psi) (h : ∀ x, diracOp c psi x = 0) (l : ℝ) (x : Spin) :
    diracOp c (fun y => psi (l • y)) x = 0 := by
  rw [dirac_dilation c hpsi l x, h (l • x), smul_zero]

/-- **The mass obstruction.**  A solution of `Dψ = m·ψ` is carried by the dilation `x ↦ l·x`
to a solution of `Dψ = (l·m)·ψ`.  Since the frozen baseline is invariant under all
dilations, no value of `m` is singled out: a nonzero mass parameter is additional input with
no provenance in the existing data. -/
theorem dirac_mass_rescales (c : CliffordAction S) {psi : Spin → S}
    (hpsi : Differentiable ℝ psi) (m : ℝ) (h : ∀ x, diracOp c psi x = m • psi x) (l : ℝ)
    (x : Spin) :
    diracOp c (fun y => psi (l • y)) x = (l * m) • (fun y => psi (l • y)) x := by
  rw [dirac_dilation c hpsi l x, h (l • x), smul_smul]

end Task15
