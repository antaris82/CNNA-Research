import Bridge.RootBlock.CL56Gram
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/4e2a7a463acf4fa5b9948ef91b1a21ea/CL56Three.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Three.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CL56

noncomputable section

def sign7 (r s i : Fin 7) : ℝ := if i = r ∨ i = s then -1 else 1

theorem sign7_det (r s : Fin 7) (h : r ≠ s) :
    Matrix.det (Matrix.diagonal (sign7 r s)) = 1 := by
  rw [Matrix.det_diagonal]
  fin_cases r <;> fin_cases s <;> (first | exact (h rfl).elim |
    norm_num [sign7, Fin.prod_univ_succ])

private theorem outside_three (i j k : Fin 7) :
    ∃ s : Fin 7, s ≠ i ∧ s ≠ j ∧ s ≠ k := by
  revert i j k
  decide +kernel

theorem alternating_component_zero (T : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hrep : ∀ i j k, i = j ∨ i = k ∨ j = k → T i j k = 0)
    (hinv : ∀ r s (_hne : r ≠ s) i j k,
      sign7 r s i * sign7 r s j * sign7 r s k * T i j k = T i j k) :
    ∀ i j k, T i j k = 0 := by
  intro i j k
  by_cases h : i = j ∨ i = k ∨ j = k
  · exact hrep i j k h
  · have hs := (not_or.mp h).1
    have ht := (not_or.mp (not_or.mp h).2).1
    obtain ⟨s, hsi, hsj, hsk⟩ := outside_three i j k
    have e := hinv i s hsi.symm i j k
    have hstd₁ : ¬ (j = i ∨ j = s) := fun hj => hj.elim (fun z => hs z.symm) (fun z => hsj z.symm)
    have hstd₂ : ¬ (k = i ∨ k = s) := fun hk => hk.elim (fun z => ht z.symm) (fun z => hsk z.symm)
    simp only [sign7, true_or, ite_true, ite_eq_right hstd₁, ite_eq_right hstd₂, mul_one] at e
    linarith

end
end CL56
