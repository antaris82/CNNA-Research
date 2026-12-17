import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/InvariantSpan.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.InvariantSpan.
-- No import line was renamed; all other lines are unchanged.

open Module

namespace CNNAComparison.C104Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def saturate : List (V →ₗ[ℝ] V) → Submodule ℝ V → Submodule ℝ V
    | [], K => K
    | t :: ts, K =>
        let L := saturate ts K
        L ⊔ L.map t

theorem le_saturate (ts : List (V →ₗ[ℝ] V)) (K : Submodule ℝ V) :
        K ≤ saturate ts K := by
    induction ts with
    | nil => exact le_rfl
    | cons t ts ih => exact ih.trans le_sup_left

theorem saturate_finite (ts : List (V →ₗ[ℝ] V)) (K : Submodule ℝ V)
        [FiniteDimensional ℝ K] : FiniteDimensional ℝ (saturate ts K) := by
    induction ts with
    | nil => exact inferInstanceAs (FiniteDimensional ℝ K)
    | cons t ts ih =>
        let : FiniteDimensional ℝ (saturate ts K) := ih
        change FiniteDimensional ℝ ↥(saturate ts K ⊔ (saturate ts K).map t)
        infer_instance

theorem saturate_invariant (ts : List (V →ₗ[ℝ] V)) (K : Submodule ℝ V)
        (hs : ∀ t ∈ ts, ∀ x, t (t x) = x)
        (hc : ∀ t ∈ ts, ∀ s ∈ ts, ∀ x, t (s x) = s (t x)) :
        ∀ t ∈ ts, ∀ x ∈ saturate ts K, t x ∈ saturate ts K := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
        have ih := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
            (fun t ht s hst => hc t (List.mem_cons_of_mem _ ht) s (List.mem_cons_of_mem _ hst))
        intro t ht x hx
        have hx' : x ∈ saturate ts K ⊔ (saturate ts K).map a := hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
        change t (y + a w) ∈ saturate ts K ⊔ (saturate ts K).map a
        rw [map_add]
        rcases List.mem_cons.mp ht with he | ht
        · subst t
          rw [hs a List.mem_cons_self w]
          have hm : a y ∈ (saturate ts K).map a := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
          exact Submodule.add_mem _ ((le_sup_right : (saturate ts K).map a ≤ _) hm)
              ((le_sup_left : saturate ts K ≤ _) hw)
        · rw [hc t (List.mem_cons_of_mem _ ht) a List.mem_cons_self w]
          have hm : a (t w) ∈ (saturate ts K).map a := Submodule.mem_map.mpr ⟨t w, ih t ht w hw, rfl⟩
          exact Submodule.add_mem _ ((le_sup_left : saturate ts K ≤ _) (ih t ht y hy))
              ((le_sup_right : (saturate ts K).map a ≤ _) hm)

theorem finite_space_contains_negative_band (K W : Submodule ℝ V)
        [FiniteDimensional ℝ K] (T : V →ₗ[ℝ] V)
        (hk : ∀ x ∈ K, T x ∈ K)
        (hfix : ∀ x ∈ Kᗮ, T x = x)
        (hneg : ∀ x ∈ W, T x = -x) :
        FiniteDimensional ℝ W := by
    apply Submodule.finiteDimensional_of_le (S₂ := K)
    intro x hx
    let y := K.starProjection x
    have hy : y ∈ K := K.starProjection_apply_mem x
    have hz : x - y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have h := hfix (x - y) hz
    rw [map_sub, hneg x hx] at h
    have hd : T y - y ∈ K := Submodule.sub_mem _ (hk y hy) hy
    have hscaled : (-(1/2) : ℝ) • (T y - y) = x := by
        have hh : T y - y = (-2 : ℝ) • x := by
            symm
            calc
                (-2 : ℝ) • x = (-x - T y) + (T y - x) := by module
                _ = (x - y) + (T y - x) := by rw [h]
                _ = T y - y := by abel
        rw [hh, smul_smul]
        norm_num
    exact hscaled ▸ Submodule.smul_mem K _ hd

end CNNAComparison.C104Orientation

#print axioms CNNAComparison.C104Orientation.le_saturate
#print axioms CNNAComparison.C104Orientation.saturate_finite
#print axioms CNNAComparison.C104Orientation.saturate_invariant
#print axioms CNNAComparison.C104Orientation.finite_space_contains_negative_band
