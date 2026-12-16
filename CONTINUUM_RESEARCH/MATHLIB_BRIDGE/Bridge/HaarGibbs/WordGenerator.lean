import Bridge.HaarGibbs.WordToeplitz
import Bridge.HaarGibbs.GibbsWeights
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate WordGenerator.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.WordGenerator.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.HaarGibbs

open Function

noncomputable section

def generatorGraph {q : ℕ} (x y : WordHilbert q) : Prop :=
  ∀ i, y i = (levelGenerator q (level q i) : ℂ) * x i

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem generator_graph_closed (q : ℕ) :
    IsClosed {z : WordHilbert q × WordHilbert q | generatorGraph z.1 z.2} := by
  have he : {z : WordHilbert q × WordHilbert q | generatorGraph z.1 z.2} =
      ⋂ i : WordIndex q, {z : WordHilbert q × WordHilbert q |
        z.2 i = (levelGenerator q (level q i) : ℂ) * z.1 i} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,generatorGraph]
  rw [he]
  apply isClosed_iInter
  intro i
  let E := lp.evalCLM ℂ (fun _ : WordIndex q => ℂ) 2 i
  exact isClosed_eq (E.continuous.comp continuous_snd)
    (continuous_const.mul (E.continuous.comp continuous_fst))

theorem generator_graph_functional {q : ℕ} (x y z : WordHilbert q)
    (hy : generatorGraph x y) (hz : generatorGraph x z) : y = z := by
  ext i
  exact (hy i).trans (hz i).symm

theorem generator_domain_iff {q : ℕ} (x : WordHilbert q) :
    (∃ y, generatorGraph x y) ↔
      Memℓp (fun i => (levelGenerator q (level q i) : ℂ) * x i) 2 := by
  constructor
  · rintro ⟨y,hy⟩
    rw [← funext hy]
    exact y.property
  · intro hm
    exact ⟨⟨_,hm⟩,fun _ => rfl⟩

theorem generator_word_eigen {q : ℕ} (j : WordIndex q) :
    generatorGraph (unitWord j) ((levelGenerator q (level q j) : ℂ) • unitWord j) := by
  intro i
  change (levelGenerator q (level q j) : ℂ) * unitWord j i =
    (levelGenerator q (level q i) : ℂ) * unitWord j i
  by_cases h : i = j
  · subst i
    rfl
  · rw [unitWord,lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]

theorem generator_prefix_covariance {q : ℕ} (u : List (Fin q)) (x y : WordHilbert q)
    (h : generatorGraph x y) :
    generatorGraph (prefixOp u x)
      (prefixOp u y + ((u.length : ℝ) * Real.log (q : ℝ) : ℝ) • prefixOp u x) := by
  intro i
  change prefixOp u y i + (((u.length : ℝ) * Real.log (q : ℝ) : ℝ) : ℂ) * prefixOp u x i =
    (levelGenerator q (level q i) : ℂ) * prefixOp u x i
  by_cases hi : i ∈ Set.range (prefixIndex u)
  · obtain ⟨k,rfl⟩ := hi
    rw [prefixOp_at,prefixOp_at,h,prefixIndex_level,levelGenerator,levelGenerator]
    push_cast
    ring
  · rw [prefixOp_off _ _ _ hi,prefixOp_off _ _ _ hi,mul_zero,mul_zero,add_zero]

end

end CNNAComparison.HaarGibbs
