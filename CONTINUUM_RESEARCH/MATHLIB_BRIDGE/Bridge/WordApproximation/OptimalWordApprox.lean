import Bridge.WordApproximation.ActualPrimitiveWords
import Bridge.WordApproximation.ActualBank
import Mathlib.Tactic.Abel
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/19284977f6fd498fa0103264a2d2f65a/OptimalWordApprox.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.OptimalWordApprox.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.CL72Density

open OmegaPair CL72

noncomputable section

local notation "V" => RealCore
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "o" => TreeN.zero

theorem actual_cut_dist_le (p : Node) (a : OmegaHaarAnchorIndex) (x y : V p) :
        dist (P p a x : V p) (P p a y : V p) ≤ dist x y := by
    have h := (real_le _ _).mp (omegaHaarCompletion_reminimize_energy_le p a (D p x y))
    rw [omegaHaarCompletion_reminimize_difference, ← actual_dist_sq_eq_energy,
        ← actual_dist_sq_eq_energy] at h
    nlinarith [dist_nonneg (x := (P p a x : V p)) (y := P p a y), dist_nonneg (x := x) (y := y)]

private theorem failure_dist_le (p : Node) (a : OmegaHaarAnchorIndex) (x y : V p) :
        dist (x - (P p a x : V p)) (y - (P p a y : V p)) ≤
            dist x y + dist (P p a x : V p) (P p a y : V p) := by
    simp only [dist_eq_norm]
    have h : (x - (P p a x : V p)) - (y - (P p a y : V p)) =
        (x - y) - ((P p a x : V p) - (P p a y : V p)) := by abel
    rw [h]
    exact norm_sub_le _ _

theorem actual_optimal_word_approximation (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
        (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
        (a b c d e f : Sc) (hu : a*a+b*b = 𝟙)
        (hvy : e*e+f*f = 𝟙) (hw : c*c+d*d = 𝟙)
        (ts : List Bool) (hm : true ∈ ts) (hs : 0 ≤ overlap a b e f) (htop : overlap a b e f < 1) :
        let x := ffWordReadyInput p v n l r z a b c d
        let y := ffWordReadyInput p v n l r z e f c d
        let u := ffWordNativeProduct p v n z a b c d ts
        let t := ffWordNativeProduct p v n z e f c d ts
        let s := overlap a b e f
        let q := productOverlap a b e f ts
        let lam := optimalAmp s q
        let Q := ffBufferRead v n z
        ∃ flag : V p,
            P p (ffBufferRead v n l) flag = flag ∧ P p Q flag = Z p ∧
            pair p flag flag = 3 - optimalSquare s q ∧
            ∀ ε : ℝ, 0 < ε → ∃ word : List OmegaHaarAnchorIndex,
            dist (p3psWord p word x : V p) (A p (S p lam u) flag : V p) < ε ∧
            dist (p3psWord p word y : V p) (A p (S p lam t) flag : V p) < ε ∧
            dist (P p Q (p3psWord p word x) : V p) (S p lam u : V p) < ε ∧
            dist (P p Q (p3psWord p word y) : V p) (S p lam t : V p) < ε ∧
            dist (D p (p3psWord p word x) (P p Q (p3psWord p word x)) : V p) flag < ε ∧
            dist (D p (p3psWord p word y) (P p Q (p3psWord p word y)) : V p) flag < ε := by
    dsimp only
    classical
    let x := ffWordReadyInput p v n l r z a b c d
    let y := ffWordReadyInput p v n l r z e f c d
    let Q := ffBufferRead v n z
    let lam := optimalAmp (overlap a b e f) (productOverlap a b e f ts)
    obtain ⟨U,flag,hU,hUx,hUy,hf,hfQ,hQx,hQy,hEf⟩ :=
        actual_flag_attainment p v n l r z hlr hlz hrz a b c d e f hu hvy hw ts hm hs htop
    refine ⟨flag, hf, hfQ, hEf, ?_⟩
    intro ε hε
    let T : V p →ₗᵢ[ℝ] V p := linearIsometryOfInner (fun x : V p => U x) hU
    obtain ⟨word, hword⟩ := actual_words_approximate_on_finset p T {x,y} (ε/2) (by linarith)
    have hx : dist (p3psWord p word x : V p) (U x : V p) < ε/2 :=
        hword x (Finset.mem_insert_self _ _)
    have hy : dist (p3psWord p word y : V p) (U y : V p) < ε/2 :=
        hword y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hrx : dist (P p Q (p3psWord p word x) : V p) (P p Q (U x) : V p) < ε/2 :=
        (actual_cut_dist_le p Q _ _).trans_lt hx
    have hry : dist (P p Q (p3psWord p word y) : V p) (P p Q (U y) : V p) < ε/2 :=
        (actual_cut_dist_le p Q _ _).trans_lt hy
    refine ⟨word, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hUx]; linarith
    · rw [← hUy]; linarith
    · rw [← hQx]; linarith
    · rw [← hQy]; linarith
    · have hfx : D p (U x) (P p Q (U x)) = flag := by
          rw [hQx, hUx]
          change ((S p lam (ffWordNativeProduct p v n z a b c d ts) : V p) + (flag : V p)) -
              (S p lam (ffWordNativeProduct p v n z a b c d ts) : V p) = (flag : V p)
          abel
      rw [← hfx]
      exact (failure_dist_le p Q _ _).trans_lt (by linarith)
    · have hfy : D p (U y) (P p Q (U y)) = flag := by
          rw [hQy, hUy]
          change ((S p lam (ffWordNativeProduct p v n z e f c d ts) : V p) + (flag : V p)) -
              (S p lam (ffWordNativeProduct p v n z e f c d ts) : V p) = (flag : V p)
          abel
      rw [← hfy]
      exact (failure_dist_le p Q _ _).trans_lt (by linarith)

end

end CNNAComparison.CL72Density

#print axioms CNNAComparison.CL72Density.actual_cut_dist_le
#print axioms CNNAComparison.CL72Density.actual_optimal_word_approximation
