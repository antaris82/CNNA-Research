import Bridge.WordApproximation.OptimalWordApprox
import Bridge.WordApproximation.ExactGainCountable
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/19284977f6fd498fa0103264a2d2f65a/CalibratedGainResolution.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.CalibratedGainResolution.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CSR CRing TField TreeR LocalStar.Rootless
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.CL72Density

open OmegaPair CL72

noncomputable section

local notation "V" => RealCore
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy

private theorem actual_energy_eq_norm_sq (p : Node) (x : V p) :
        realValue (E p x) = ‖x‖^2 := by
    rw [← omegaHaarCompletion_pair_self]
    exact real_inner_self_eq_norm_sq x

theorem actual_two_copy_optimum_in_word_gain_closure
        (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
        (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z) (s : ℝ) (hs : s ∈ Set.Ioo 0 1) :
        optimalSquare s (s*s) ∈ closure (Set.range (observableWordGain p v n l r z)) := by
    let u : V p := ffWordNativeProduct p v n z 𝟙 𝟘 𝟙 𝟘 [true,true]
    let lam := optimalAmp s (s*s)
    let target : V p := S p lam u
    have hu : (𝟙 : Sc)*𝟙+𝟘*𝟘 = 𝟙 := by rw [CSR.one_mul, CSR.zero_mul, CSR.add_zero]
    obtain ⟨hb,h₁,h₂⟩ := calibrated_two_copy_parameters hs
    have hss : s*s ≤ s := (mul_le_of_le_one_right hs.1.le hs.2.le)
    have hq : 0 ≤ optimalSquare s (s*s) := (optimal_bounds s (s*s) hss hs.2).1.le
    have htarget : ‖target‖^2 = optimalSquare s (s*s) := by
        rw [← actual_energy_eq_norm_sq, show (target : V p) = (S p lam u : V p) from rfl,
            omegaHaarCompletion_energy_scale]
        have he : E p u = 𝟙 := ff_wb_native_product_energy p v n z _ _ _ _ hu hu [true,true]
        rw [he, CSR.mul_one, real_mul]
        change realValue (realInput (Real.sqrt (optimalSquare s (s*s)))) *
            realValue (realInput (Real.sqrt (optimalSquare s (s*s)))) = _
        rw [realInput_spec, ← pow_two, Real.sq_sqrt hq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hc : Continuous (fun x : V p => ‖x‖^2) := continuous_norm.pow 2
    obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := target))) ε hε
    have h₁' : CL72.overlap 𝟙 𝟘 (realInput s) (secondCalibrated s) = s := h₁
    have h₂' : CL72.productOverlap 𝟙 𝟘 (realInput s) (secondCalibrated s) [true,true] = s*s := h₂
    have hopt := actual_optimal_word_approximation p v n l r z hlr hlz hrz 𝟙 𝟘 𝟙 𝟘
        (realInput s) (secondCalibrated s) hu hb hu [true,true] (by simp)
        (by rw [h₁']; exact hs.1.le) (by rw [h₁']; exact hs.2)
    dsimp only at hopt
    rw [h₁',h₂'] at hopt
    obtain ⟨flag,hl,hzero,henergy,happrox⟩ := hopt
    obtain ⟨w,hx,hy,hreadx,hready,hfailx,hfaily⟩ := happrox δ hδ
    refine ⟨observableWordGain p v n l r z w, ⟨w,rfl⟩, ?_⟩
    have hm := hd hreadx
    change dist (‖(P p (ffBufferRead v n z) (p3psWord p w (fixedReadInput p v n l r z)) : V p)‖^2)
        (‖target‖^2) < ε at hm
    rw [← actual_energy_eq_norm_sq, htarget] at hm
    rw [_root_.dist_comm]
    exact hm

theorem actual_two_copy_optimum_limit_not_value
        (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
        (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z) :
        ∃ s ∈ Set.Ioo (0 : ℝ) 1,
            optimalSquare s (s*s) ∈ closure (Set.range (observableWordGain p v n l r z)) ∧
            optimalSquare s (s*s) ∉ Set.range (observableWordGain p v n l r z) := by
    obtain ⟨s,hs,hnorm,h1,h2,hnot⟩ := actual_two_copy_exact_gain_can_fail p v n l r z
    refine ⟨s,hs,actual_two_copy_optimum_in_word_gain_closure p v n l r z hlr hlz hrz s hs,?_⟩
    rintro ⟨w,h⟩
    exact hnot w h

end

end CNNAComparison.CL72Density

#print axioms CNNAComparison.CL72Density.actual_two_copy_optimum_in_word_gain_closure
#print axioms CNNAComparison.CL72Density.actual_two_copy_optimum_limit_not_value
