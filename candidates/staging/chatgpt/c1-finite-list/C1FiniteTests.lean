import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace CNNAComparison.FiniteTests

noncomputable section

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {m : ℕ}

local notation "EndV" => V →L[ℝ] V
local notation "W" => PiLp 2 (fun _ : Fin m => V)

private def diag (m : ℕ) (T : EndV) :
    PiLp 2 (fun _ : Fin m => V) →L[ℝ] PiLp 2 (fun _ : Fin m => V) where
    toFun x := WithLp.toLp 2 (fun i => T (x i))
    map_add' x y := PiLp.ext (fun i => map_add T (x i) (y i))
    map_smul' r x := PiLp.ext (fun i => map_smul T r (x i))
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin m => V)).comp
        (continuous_pi (fun i => T.continuous.comp (PiLp.continuous_apply 2 _ i)))

private def put (j : Fin m) : V →L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => V)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin m => V) j)

private theorem put_at (j : Fin m) (v : V) : put j v j = v :=
    PiLp.single_eq_same (β := fun _ : Fin m => V) 2 j v

private theorem put_off {i j : Fin m} (h : i ≠ j) (v : V) : put j v i = 0 :=
    PiLp.single_eq_of_ne (β := fun _ : Fin m => V) 2 h v

private theorem put_map (T : EndV) (j : Fin m) (v : V) :
    put j (T v) = diag m T (put j v) := by
    apply PiLp.ext
    intro i
    change put j (T v) i = T (put j v i)
    by_cases h : i = j
    · subst i
      rw [put_at, put_at]
    · rw [put_off h, put_off h, map_zero]

private theorem sum_put (x : W) : (∑ j, put j (x j)) = x := by
    apply PiLp.ext
    intro i
    let π : W →L[ℝ] V := PiLp.proj 2 _ i
    change π (∑ j, put j (x j)) = x i
    rw [map_sum, Finset.sum_eq_single i]
    · exact put_at i (x i)
    · intro j _ h
      exact put_off (Ne.symm h) (x j)
    · exact fun hn => False.elim (hn (Finset.mem_univ _))

private def block (Q : W →L[ℝ] W) (i j : Fin m) : EndV :=
    (PiLp.proj 2 (fun _ : Fin m => V) i).comp (Q.comp (put j))

private theorem block_commutes (Q : W →L[ℝ] W) (T : EndV)
    (h : ∀ x, Q (diag m T x) = diag m T (Q x)) (i j : Fin m) :
    Commute (block Q i j) T := by
    apply ContinuousLinearMap.ext
    intro v
    change Q (put j (T v)) i = T (Q (put j v) i)
    rw [put_map, h]
    rfl

private theorem from_blocks (Q : W →L[ℝ] W) (T : EndV)
    (h : ∀ i j, Commute (block Q i j) T) (x : W) :
    Q (diag m T x) = diag m T (Q x) := by
    rw [← sum_put x]
    rw [map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← put_map]
    apply PiLp.ext
    intro i
    exact congrArg (fun U : EndV => U (x j)) (h i j).eq

private def orbit (A : Subalgebra ℝ (EndV)) (x : W) : Submodule ℝ W where
    carrier := {y | ∃ T ∈ A, diag m T x = y}
    zero_mem' := ⟨0, A.zero_mem, rfl⟩
    add_mem' := by
        rintro _ _ ⟨T, ht, rfl⟩ ⟨U, hu, rfl⟩
        exact ⟨T + U, A.add_mem ht hu, rfl⟩
    smul_mem' := by
        rintro r _ ⟨T, ht, rfl⟩
        exact ⟨r • T, A.smul_mem ht r, rfl⟩

private theorem orbit_invariant (A : Subalgebra ℝ (EndV)) (x : W)
    (T : EndV) (ht : T ∈ A) :
    Set.MapsTo (diag m T) (orbit A x : Set W) (orbit A x : Set W) := by
    rintro _ ⟨S, hs, rfl⟩
    exact ⟨T * S, A.mul_mem ht hs, rfl⟩

variable [CompleteSpace V]

private theorem projection_commutes (M : Submodule ℝ W) [M.HasOrthogonalProjection]
    (T : EndV) (hs : IsSelfAdjoint T)
    (hi : Set.MapsTo (diag m T) (M : Set W) (M : Set W)) (x : W) :
    M.starProjection (diag m T x) = diag m T (M.starProjection x) := by
    have symm (u v : W) : ⟪diag m T u, v⟫_ℝ = ⟪u, diag m T v⟫_ℝ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl (fun i _ => hs.isSymmetric (u i) (v i))
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hi (M.orthogonalProjectionOnto x).property
    intro y hy
    rw [← map_sub, symm]
    exact Submodule.starProjection_inner_eq_zero x _ (hi hy)

theorem simultaneous {ι : Type*} (P : ι → EndV) (hs : ∀ a, IsSelfAdjoint (P a))
    (T : EndV) (hb : ∀ S : EndV, (∀ a, Commute S (P a)) → Commute S T)
    (x : Fin m → V) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ Algebra.adjoin ℝ (Set.range P), ∀ i, ‖U (x i) - T (x i)‖ < ε := by
    let A := Algebra.adjoin ℝ (Set.range P)
    let v : W := WithLp.toLp 2 x
    let M := (orbit A v).topologicalClosure
    have : CompleteSpace M := (orbit A v).isClosed_topologicalClosure.completeSpace_coe
    have hQ (i j : Fin m) : Commute (block M.starProjection i j) T := by
        apply hb
        intro a
        have ha : P a ∈ A := Algebra.subset_adjoin (Set.mem_range_self a)
        have hi := (orbit_invariant A v (P a) ha).closure (diag m (P a)).continuous
        exact block_commutes M.starProjection (P a) (projection_commutes M (P a) (hs a) hi) i j
    have hv : v ∈ M := (orbit A v).le_topologicalClosure ⟨1, A.one_mem, rfl⟩
    have hTv : diag m T v ∈ M := by
        apply Submodule.starProjection_eq_self_iff.mp
        rw [from_blocks M.starProjection T hQ, Submodule.starProjection_eq_self_iff.mpr hv]
    change diag m T v ∈ closure (orbit A v : Set W) at hTv
    obtain ⟨y, ⟨U, hU, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hTv ε hε
    rw [dist_comm, dist_eq_norm] at hy
    refine ⟨U, hU, fun i => ?_⟩
    exact (PiLp.norm_apply_le (diag m U v - diag m T v) i).trans_lt hy

end

end CNNAComparison.FiniteTests
