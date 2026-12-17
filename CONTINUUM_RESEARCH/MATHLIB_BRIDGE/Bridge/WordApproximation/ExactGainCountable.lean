import Phase3_0196.GenesisDRPWordDistance
import Bridge.RealEvaluation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Phase3_0152.PrimitiveWordEval
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/19284977f6fd498fa0103264a2d2f65a/ExactGainCountable.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.ExactGainCountable.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR LocalStar LocalStar.Rootless

namespace CNNAComparison.CL72Density


noncomputable section

local notation "o" => TreeN.zero
local notation "A" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize
local notation "Node" => OmegaNode TreeN.zero
local notation "Vec" => OmegaHaarNamedEnergyCompletion
local notation "Sc" => TreeR QStar

abbrev exactTestOverlap (e f : Sc) : ℝ := realValue ((𝟙 : Sc)*e+𝟘*f)
abbrev exactTestTwoCopy (e f : Sc) : ℝ :=
    realValue (ffWordPairGain ((𝟙 : Sc)*e+𝟘*f) 𝟙 [true,true])
abbrev twoCopyOptimum (s : ℝ) : ℝ := (1-s)/(1-s*s)

private theorem treeN_countable : Countable TreeN :=
    (show Function.Injective count from fun _ _ h => by
        simpa only [path_count] using congrArg path h).countable

private theorem treeZ_countable : Countable TreeZ := by
    let : Countable TreeN := treeN_countable
    apply Function.Injective.countable (f := fun z : TreeZ => (z.pos,z.neg))
    intro a b h
    exact TreeZ.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private def nodeCode : Node → TreeZ × Option (TreeN × List TreeN)
    | .spine z => (z,none)
    | .side z c _ w => (z,some (c,w))

private theorem nodeCode_injective : Function.Injective nodeCode := by
    intro x y he
    cases x with
    | spine z =>
      cases y with
      | spine z' => exact congrArg OmegaNode.spine (congrArg Prod.fst he)
      | side z' d h w => cases congrArg Prod.snd he
    | side z c h w =>
      cases y with
      | spine z' => cases congrArg Prod.snd he
      | side z' c' h' w' =>
        have hz : z = z' := congrArg Prod.fst he
        have hp : (c,w) = (c',w') := Option.some.inj (congrArg Prod.snd he)
        cases hz
        cases (congrArg Prod.fst hp)
        cases (congrArg Prod.snd hp)
        rfl

theorem actual_cut_indices_countable : Countable A := by
    let : Countable TreeN := treeN_countable
    let : Countable TreeZ := treeZ_countable
    let : Countable Node := nodeCode_injective.countable
    apply Function.Injective.countable (f := fun a : A => (a.root,a.b))
    intro a b h
    cases a
    cases b
    cases (congrArg Prod.fst h)
    cases (congrArg Prod.snd h)
    rfl

def fixedReadInput (p v : Node) (n : TreeN) (l r z : Child (r248Arity n)) : Vec p :=
    ffWordReadyInput p v n l r z 𝟙 𝟘 𝟙 𝟘

def observableWordGain (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
        (w : List A) : ℝ :=
    realValue (omegaHaarCompletion_energy p
        (P p (ffBufferRead v n z) (p3psWord p w (fixedReadInput p v n l r z))))

def exactOptimalParameters (p v : Node) (n : TreeN) (l r z : Child (r248Arity n)) : Set ℝ :=
    {s | s ∈ Set.Ioo 0 1 ∧ ∃ w : List A,
        observableWordGain p v n l r z w = twoCopyOptimum s}

private theorem two_copy_optimal_eq {s : ℝ} (h : s ∈ Set.Ioo 0 1) :
        twoCopyOptimum s = (1+s)⁻¹ := by
    have hu : 0 < 1+s := by linarith [h.1]
    have hl : 0 < 1-s := by linarith [h.2]
    have hh : 0 < 1-s*s := by nlinarith [mul_pos hl hu]
    unfold twoCopyOptimum
    apply (div_eq_iff hh.ne').mpr
    calc
        1-s = (1+s)⁻¹ * ((1+s)*(1-s)) := by rw [← _root_.mul_assoc, inv_mul_cancel₀ hu.ne', _root_.one_mul]
        _ = _ := by congr 1; ring

private theorem two_copy_optimal_inj : Set.InjOn (fun s : ℝ => twoCopyOptimum s) (Set.Ioo 0 1) := by
    intro s hs t ht he
    change twoCopyOptimum s = twoCopyOptimum t at he
    rw [two_copy_optimal_eq hs, two_copy_optimal_eq ht] at he
    have h := inv_injective he
    linarith

theorem exact_optimal_parameters_countable (p v : Node) (n : TreeN) (l r z : Child (r248Arity n)) :
        (exactOptimalParameters p v n l r z).Countable := by
    let : Countable A := actual_cut_indices_countable
    apply Set.MapsTo.countable_of_injOn (f := fun s : ℝ => twoCopyOptimum s)
        (t := Set.range (observableWordGain p v n l r z))
    · intro s hs
      exact hs.2
    · intro s hs t ht
      exact two_copy_optimal_inj hs.1 ht.1
    · exact Set.countable_range _

def secondCalibrated (s : ℝ) : Sc :=
    realInput (Real.sqrt (1-s*s))

theorem calibrated_two_copy_parameters {s : ℝ} (h : s ∈ Set.Ioo 0 1) :
        realInput s * realInput s + secondCalibrated s * secondCalibrated s = (𝟙 : Sc) ∧
        exactTestOverlap (realInput s) (secondCalibrated s) = s ∧
        exactTestTwoCopy (realInput s) (secondCalibrated s) = s*s := by
    have hh : 0 ≤ 1-s*s := by nlinarith [mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)]
    refine ⟨?_,?_,?_⟩
    · apply real_injective
      unfold secondCalibrated
      rw [real_add, real_mul, real_mul, realInput_spec, realInput_spec, ← pow_two (Real.sqrt (1-s*s)), Real.sq_sqrt hh,
          real_one]
      ring
    · unfold exactTestOverlap
      rw [CSR.one_mul, CSR.zero_mul, CSR.add_zero, realInput_spec]
    · unfold exactTestTwoCopy
      rw [CSR.one_mul, CSR.zero_mul, CSR.add_zero]
      change realValue (realInput s * (realInput s * 𝟙)) = s*s
      rw [CSR.mul_one, real_mul, realInput_spec]

theorem actual_two_copy_exact_gain_can_fail (p v : Node) (n : TreeN) (l r z : Child (r248Arity n)) :
        ∃ s ∈ Set.Ioo (0 : ℝ) 1,
            realInput s * realInput s + secondCalibrated s * secondCalibrated s = (𝟙 : Sc) ∧
            exactTestOverlap (realInput s) (secondCalibrated s) = s ∧
            exactTestTwoCopy (realInput s) (secondCalibrated s) = s*s ∧
            ∀ w : List A, observableWordGain p v n l r z w ≠ twoCopyOptimum s := by
    classical
    have he : ¬ Set.Ioo (0 : ℝ) 1 ⊆ exactOptimalParameters p v n l r z := by
        intro h
        have hc := (exact_optimal_parameters_countable p v n l r z).mono h
        exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Ioo_countable_iff.mp hc)
    obtain ⟨s,hs,hn⟩ := Set.not_subset.mp he
    obtain ⟨hnorm,h1,h2⟩ := calibrated_two_copy_parameters hs
    exact ⟨s,hs,hnorm,h1,h2,fun w h => hn ⟨hs,w,h⟩⟩

end

end CNNAComparison.CL72Density

#print axioms CNNAComparison.CL72Density.actual_cut_indices_countable
#print axioms CNNAComparison.CL72Density.exact_optimal_parameters_countable
#print axioms CNNAComparison.CL72Density.calibrated_two_copy_parameters
#print axioms CNNAComparison.CL72Density.actual_two_copy_exact_gain_can_fail
