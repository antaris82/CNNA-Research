import Kinematics.CompatibilityImports
import Kinematics.Task16Phase
import Kinematics.Task15Quantization

/-!
# Task 16, Part C : the prerequisites of a positive-frequency decomposition

Task 15 recorded `positiveFrequencyStatus = NEW_INPUT_REQUIRED`, justified by the
nonuniqueness of complex structures (`Task15.conj_sq_neg_one`,
`Task15.two_complex_structures_on_plane`, `Task15.hodgeStar_ne_neg`).

This module separates two things that the Task-15 record conflated.

* **What the `J² = -1` theorems prove.**  Exactly this: the equation `J² = -1` does not by
  itself single out a `J`, because its solution set is stable under conjugation and already
  contains two distinct elements on the frozen bivector space
  (`sq_neg_one_underdetermined_on_bivectors`).  The statement is about the *algebraic*
  bivector space `Λ²𝒮`, not about a space of solutions of a field equation, and it is not a
  theorem about what a future-oriented dynamical structure could or could not select.

* **What a positive-frequency decomposition would need.**  A carrier: a solution space of a
  chosen field equation, a time-translation action on it, an energy/frequency notion, and a
  bilinear/symplectic pairing with respect to which the decomposition is orthogonal.  Of
  these, the repository supplies — after this module — only the first two, and only for the
  Dirac-type operator that Task 15 constructed:

  - `solSpace` : the massless solutions of `Task15.diracOp` form a real subspace;
  - `translate_mem_solSpace` : translations (in particular time translations) act on it.

  There is **no** energy operator, **no** frequency notion and **no** invariant
  bilinear/symplectic form on this space anywhere in the project, and Task 16 is explicitly
  forbidden from introducing one.  The honest verdict is therefore
  `POSITIVE_FREQUENCY_PREMATURE`: the phrase "positive-frequency decomposition" does not yet
  have a formally defined carrier, so neither canonicity nor noncanonicity of such a
  decomposition can be asserted.

Nothing here quantizes anything, and no Hilbert-space, Fock-space or vacuum structure is
introduced.
-/

noncomputable section

namespace Task16

open Task9 Task10 Task15

/-! ## C1. What the `J² = -1` theorems actually say -/

/-- **C2 (exact scope of the Task-15 nonuniqueness result).**  On the frozen bivector space
the equation `J² = -1` has at least two distinct solutions.  Hence that equation alone never
selects a complex structure.  It says nothing about whether some *additional* structure —
for example a dynamical solution space with a time orientation — could select one; no such
structure exists in this project. -/
theorem sq_neg_one_underdetermined_on_bivectors :
    ∃ J K : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin),
      (∀ z, J (J z) = -z) ∧ (∀ z, K (K z) = -z) ∧ J ≠ K := by
  refine ⟨hodgeStar, -hodgeStar, hodgeStar_star, ?_, hodgeStar_ne_neg⟩
  intro z
  simp [hodgeStar_star]

/-! ## C2. The prerequisites that do exist: a linear solution space with translations -/

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Additivity of the Dirac-type operator on differentiable fields. -/
theorem diracOp_add (c : CliffordAction S) {psi phi : Spin → S} (hpsi : Differentiable ℝ psi)
    (hphi : Differentiable ℝ phi) (x : Spin) :
    diracOp c (psi + phi) x = diracOp c psi x + diracOp c phi x := by
  have hd : fderiv ℝ (psi + phi) x = fderiv ℝ psi x + fderiv ℝ phi x :=
    fderiv_add (hpsi x) (hphi x)
  simp only [diracOp, hd, add_apply, map_add]
  rw [Finset.sum_add_distrib]
  abel

/-- Homogeneity of the Dirac-type operator. -/
theorem diracOp_smul (c : CliffordAction S) {psi : Spin → S} (hpsi : Differentiable ℝ psi)
    (r : ℝ) (x : Spin) : diracOp c (r • psi) x = r • diracOp c psi x := by
  have hd : fderiv ℝ (r • psi) x = r • fderiv ℝ psi x := fderiv_const_smul (hpsi x) r
  simp only [diracOp, hd, smul_apply, map_smul, smul_sub, Finset.smul_sum]

/-- **C2 (carrier, part 1).**  The differentiable solutions of the massless Dirac-type
equation form a real linear subspace of the space of fields. -/
def solSpace (c : CliffordAction S) : Submodule ℝ (Spin → S) where
  carrier := {psi | Differentiable ℝ psi ∧ ∀ x, diracOp c psi x = 0}
  zero_mem' := by
    refine ⟨differentiable_const 0, fun x => ?_⟩
    simp [diracOp]
  add_mem' := by
    rintro psi phi ⟨hpsi, h1⟩ ⟨hphi, h2⟩
    refine ⟨hpsi.add hphi, fun x => ?_⟩
    rw [diracOp_add c hpsi hphi x, h1 x, h2 x, add_zero]
  smul_mem' := by
    rintro r psi ⟨hpsi, h1⟩
    refine ⟨hpsi.const_smul r, fun x => ?_⟩
    rw [diracOp_smul c hpsi r x, h1 x, smul_zero]

theorem mem_solSpace_iff (c : CliffordAction S) (psi : Spin → S) :
    psi ∈ solSpace c ↔ Differentiable ℝ psi ∧ ∀ x, diracOp c psi x = 0 := Iff.rfl

/-- Translating a field translates its derivative. -/
theorem fderiv_translate {psi : Spin → S} (hpsi : Differentiable ℝ psi) (a x u : Spin) :
    fderiv ℝ (fun y => psi (y + a)) x u = fderiv ℝ psi (x + a) u := by
  have hg : HasFDerivAt (fun y : Spin => y + a) (ContinuousLinearMap.id ℝ Spin) x := by
    simpa using (hasFDerivAt_id x).add_const a
  have hc : HasFDerivAt (fun y => psi (y + a))
      ((fderiv ℝ psi (x + a)).comp (ContinuousLinearMap.id ℝ Spin)) x :=
    (hpsi (x + a)).hasFDerivAt.comp x hg
  rw [hc.fderiv]
  simp

/-- The Dirac-type operator commutes with translations of the base. -/
theorem diracOp_translate (c : CliffordAction S) {psi : Spin → S} (hpsi : Differentiable ℝ psi)
    (a x : Spin) : diracOp c (fun y => psi (y + a)) x = diracOp c psi (x + a) := by
  simp only [diracOp, fderiv_translate hpsi]

/-- **C2 (carrier, part 2).**  Translations — in particular translations in the frozen time
direction `sOne` — act on the solution space. -/
theorem translate_mem_solSpace (c : CliffordAction S) {psi : Spin → S}
    (hpsi : psi ∈ solSpace c) (a : Spin) : (fun y => psi (y + a)) ∈ solSpace c := by
  obtain ⟨hd, h0⟩ := hpsi
  refine ⟨fun x => (hd (x + a)).comp x ((differentiable_id x).add_const a), fun x => ?_⟩
  rw [diracOp_translate c hd a x, h0 (x + a)]

/-- The time-translation flow on the solution space: `ψ ↦ ψ(· + s·1)`. -/
theorem timeTranslate_mem_solSpace (c : CliffordAction S) {psi : Spin → S}
    (hpsi : psi ∈ solSpace c) (s : ℝ) : (fun y => psi (y + s • sOne)) ∈ solSpace c :=
  translate_mem_solSpace c hpsi (s • sOne)

/-! ## C3. The Task-16 statement about positive frequency -/

/-- **Task 16, Part C.**  What the repository has, and exactly that:

1. the equation `J² = -1` is underdetermined on the frozen bivector space (this is the
   entire content of the Task-15 quantization-boundary theorems);
2. a linear solution space of the massless Dirac-type equation exists;
3. time translations act on it.

Missing, and *not* supplied here: an energy/frequency notion and an invariant
bilinear/symplectic pairing.  Without those, "positive-frequency decomposition" has no
carrier, and no claim — canonical or noncanonical — can be made about it. -/
theorem task16_positive_frequency_statement (c : CliffordAction WeylS) :
    (∃ J K : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin),
        (∀ z, J (J z) = -z) ∧ (∀ z, K (K z) = -z) ∧ J ≠ K)
    ∧ (∀ psi phi : Spin → WeylS, psi ∈ solSpace c → phi ∈ solSpace c →
        psi + phi ∈ solSpace c)
    ∧ (∀ (psi : Spin → WeylS) (s : ℝ), psi ∈ solSpace c →
        (fun y => psi (y + s • sOne)) ∈ solSpace c) :=
  ⟨sq_neg_one_underdetermined_on_bivectors,
    fun _ _ hp hq => (solSpace c).add_mem hp hq,
    fun _ s hp => timeTranslate_mem_solSpace c hp s⟩

end Task16
