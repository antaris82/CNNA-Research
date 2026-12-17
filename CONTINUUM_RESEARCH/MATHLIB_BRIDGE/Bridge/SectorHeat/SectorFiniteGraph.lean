import Bridge.SectorHeat.SectorAssociatedForm
import Bridge.SectorHeat.SectorNativeTower
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorFiniteGraph.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorFiniteGraph.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CNNAComparison LocalStar LocalStar.Rootless
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

def finiteGenerator (n : ℕ) (f : SectorL2 q) : SectorL2 q :=
    ∑ k ∈ Finset.range n, boundaryRate (q : ℝ) k • cylinderDetail q k f

theorem finiteGenerator_graph {n : ℕ} {f : SectorL2 q} (hf : f ∈ cylinderSpace q n) :
    (f,finiteGenerator q n f) ∈ generatorGraph q := by
    constructor
    · change cylinderAverage q 0 (finiteGenerator q n f) = 0
      rw [finiteGenerator,map_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [map_smul,cylinderAverage_detail_of_le q (Nat.zero_le k),smul_zero]
    · intro k
      change cylinderDetail q k (finiteGenerator q n f) =
          boundaryRate (q : ℝ) k • cylinderDetail q k f
      rw [finiteGenerator,map_sum]
      by_cases hk : k ∈ Finset.range n
      · rw [Finset.sum_eq_single_of_mem k hk]
        · rw [map_smul,cylinderDetail_product,ite_eq_left rfl]
        · intro b _ hbk
          rw [map_smul,cylinderDetail_product,ite_eq_right (Ne.symm hbk),smul_zero]
      · have hk' : n ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
        have hz : cylinderDetail q k f = 0 := by
          change cylinderAverage q (k+1) f - cylinderAverage q k f = 0
          rw [cylinderAverage_fixes q (cylinderSpace_le q (hk'.trans (Nat.le_succ k)) hf),
              cylinderAverage_fixes q (cylinderSpace_le q hk' hf),sub_self]
        rw [hz,smul_zero]
        apply Finset.sum_eq_zero
        intro b hb
        have hne : k ≠ b := fun he => hk (he.symm ▸ hb)
        rw [map_smul,cylinderDetail_product,ite_eq_right hne,smul_zero]

theorem finiteGenerator_graph_closure :
    closure {x : SectorL2 q × SectorL2 q | ∃ n, x.1 ∈ cylinderSpace q n ∧ x.2 = finiteGenerator q n x.1} =
      generatorGraph q := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ (generatorGraph_closed q)
      rintro ⟨f,g⟩ ⟨n,hf,he⟩
      change g = finiteGenerator q n f at he
      rw [he]
      exact finiteGenerator_graph q hf
    · rw [← generatorGraph_core q]
      apply closure_mono
      rintro ⟨f,g⟩ ⟨hg,n,hf,_⟩
      exact ⟨n,hf,generatorGraph_unique q hg (finiteGenerator_graph q hf)⟩

theorem trackedGenerator_limit {f g : SectorL2 q} (u : ℕ → SectorL2 q) (d : ℕ → ℕ)
    (hu : ∀ j, u j ∈ cylinderSpace q (d j))
    (hf : Filter.Tendsto u Filter.atTop (nhds f))
    (hg : Filter.Tendsto (fun j => finiteGenerator q (d j) (u j)) Filter.atTop (nhds g)) :
    (f,g) ∈ generatorGraph q :=
    (generatorGraph_closed q).mem_of_tendsto (hf.prodMk_nhds hg)
      (Filter.Eventually.of_forall (fun j => finiteGenerator_graph q (hu j)))

omit [NeZero q] in
theorem finite_jump_density (k : ℕ) :
    ∑ n ∈ Finset.range (k+1), formIncrement q n * (q : ℝ)^n =
      ((q : ℝ)-1)*((q : ℝ)^(2*k+1)+1)/((q : ℝ)+1) := by
    let Q := (q : ℝ)
    have hQ : Q + 1 ≠ 0 := by unfold Q; positivity
    induction k with
    | zero =>
        rw [Finset.sum_range_one]
        change (Q-1)*Q^0*Q^0 = (Q-1)*(Q^1+1)/(Q+1)
        rw [pow_zero,pow_one,mul_one,mul_one,mul_div_cancel_right₀ _ hQ]
    | succ k ih =>
        rw [Finset.sum_range_succ,ih]
        change (Q-1)*(Q^(2*k+1)+1)/(Q+1) +
            (boundaryRate Q (k+1) - boundaryRate Q k) * Q^(k+1) =
          (Q-1)*(Q^(2*(k+1)+1)+1)/(Q+1)
        unfold boundaryRate
        rw [show 2*k+1 = k+k+1 by omega,show 2*(k+1)+1 = k+k+3 by omega]
        simp only [pow_add,pow_one]
        field_simp
        ring

end
end CL36Sector
