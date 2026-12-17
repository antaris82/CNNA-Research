import Bridge.SectorHeat.SectorMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorCylinders.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorCylinders.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory
open scoped ENNReal BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ)

local instance finBorel (k : ℕ) : BorelSpace (Fin k) := ⟨borel_eq_top_of_discrete.symm⟩

def cylinderFunction (n : ℕ) (f : Prefix q n → ℝ) : C(Path q, ℝ) where
    toFun x := f (restrictPrefix q n x)
    continuous_toFun := continuous_of_discreteTopology.comp (continuous_restrictPrefix q n)

theorem cylinderFunction_apply (n : ℕ) (f : Prefix q n → ℝ) (x : Path q) :
    cylinderFunction q n f x = f (restrictPrefix q n x) := rfl

def prefixTruncate {m n : ℕ} (h : n ≤ m) (a : Prefix q m) : Prefix q n :=
    fun i => a (Fin.castLE h i)

theorem restrictPrefix_truncate {m n : ℕ} (h : n ≤ m) (x : Path q) :
    prefixTruncate q h (restrictPrefix q m x) = restrictPrefix q n x := rfl

theorem cylinderFunction_refine {m n : ℕ} (h : n ≤ m) (f : Prefix q n → ℝ) :
    cylinderFunction q m (fun a => f (prefixTruncate q h a)) = cylinderFunction q n f := rfl

def cylinderAlgebra : Subalgebra ℝ C(Path q, ℝ) where
    carrier := {f | ∃ n g, cylinderFunction q n g = f}
    zero_mem' := ⟨0,fun _ => 0,rfl⟩
    one_mem' := ⟨0,fun _ => 1,rfl⟩
    add_mem' := by
        rintro _ _ ⟨n,f,rfl⟩ ⟨m,g,rfl⟩
        refine ⟨max n m,fun a => f (prefixTruncate q (Nat.le_max_left n m) a) +
            g (prefixTruncate q (Nat.le_max_right n m) a),?_⟩
        ext x
        rfl
    mul_mem' := by
        rintro _ _ ⟨n,f,rfl⟩ ⟨m,g,rfl⟩
        refine ⟨max n m,fun a => f (prefixTruncate q (Nat.le_max_left n m) a) *
            g (prefixTruncate q (Nat.le_max_right n m) a),?_⟩
        ext x
        rfl
    algebraMap_mem' c := ⟨0,fun _ => c,rfl⟩

theorem cylinderAlgebra_separates : (cylinderAlgebra q).SeparatesPoints := by
    intro x y hxy
    classical
    have hex : ∃ k : ℕ, x k ≠ y k := by
        by_contra hn
        push Not at hn
        exact hxy (funext hn)
    obtain ⟨k,hk⟩ := hex
    let j : Fin (k+1) := ⟨k,Nat.lt_succ_self _⟩
    let f : Prefix q (k+1) → ℝ := fun a => if a j = x k then 1 else 0
    refine ⟨_,⟨cylinderFunction q (k+1) f,⟨k+1,f,rfl⟩,rfl⟩,?_⟩
    change (if x k = x k then (1 : ℝ) else 0) ≠ if y k = x k then (1 : ℝ) else 0
    rw [ite_eq_left rfl,ite_eq_right hk.symm]
    exact one_ne_zero

theorem cylinderFunctions_uniform_dense : Dense (cylinderAlgebra q : Set C(Path q, ℝ)) := by
    intro f
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints (cylinderAlgebra q)
        (cylinderAlgebra_separates q) f

variable [NeZero q]

abbrev SectorL2 := Lp ℝ 2 (sectorMeasure q)

def cylinderL2 (n : ℕ) (f : Prefix q n → ℝ) : SectorL2 q :=
    ContinuousMap.toLp 2 (sectorMeasure q) ℝ (cylinderFunction q n f)

theorem cylinderL2_ae (n : ℕ) (f : Prefix q n → ℝ) :
    (cylinderL2 q n f : Path q → ℝ) =ᵐ[sectorMeasure q] fun x => f (restrictPrefix q n x) :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sectorMeasure q) (cylinderFunction q n f)

theorem cylinderL2_inner (n : ℕ) (f g : Prefix q n → ℝ) :
    inner ℝ (cylinderL2 q n f) (cylinderL2 q n g) =
      ((q : ℝ)^n)⁻¹ * ∑ a, f a * g a := by
    rw [cylinderL2,cylinderL2,ContinuousMap.inner_toLp]
    simp only [cylinderFunction_apply,starRingEnd_apply,star_trivial,mul_comm (g _)]
    exact prefix_integral q n (fun a => f a * g a)

theorem cylinderL2_dense : Dense {f : SectorL2 q | ∃ n g, cylinderL2 q n g = f} := by
    let clm : C(Path q, ℝ) →L[ℝ] SectorL2 q := ContinuousMap.toLp 2 (sectorMeasure q) ℝ
    have hclm : DenseRange (clm : C(Path q, ℝ) → SectorL2 q) :=
        ContinuousMap.toLp_denseRange (𝕜 := ℝ) ℝ (sectorMeasure q) (by norm_num)
    apply hclm.dense_of_mapsTo clm.continuous (cylinderFunctions_uniform_dense q)
    rintro f ⟨n,g,hg⟩
    exact ⟨n,g,congrArg clm hg⟩

end
end CL36Sector
