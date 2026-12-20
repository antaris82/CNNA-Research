import Phase3_0231.CL229TurnBound

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.OtherPower
open StarCompression StarStride OtherRoot RootLayer

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "R" => omegaHaarCompletion_rebase
local notation "t" => omegaRealTwo
local notation "U" => r163EdgeUnit
local notation "δ" => r73HaarSqDist

def power (p u : N) (n m r : TreeN) (x : H p) : H p :=
    R u p (orbit u n m r (R p u x))

theorem power_step (p u : N) (n m r : TreeN) (x : H p) :
    power p u n m (TreeN.succ r) x = move p u n m (power p u n m r x) := by
    unfold power move
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    rfl

theorem orbit_fixed (u : N) (n m r : TreeN) (x : H u) (hx : turn u n m x = x) :
    orbit u n m r x = x := by
    induction r with
    | nil => rfl
    | cons i r ih =>
      cases i
      exact (congrArg (turn u n m) ih).trans hx

theorem orbit_distance (u : N) (n m r : TreeN) (x y : H u) (hy : turn u n m y = y) :
    δ u (orbit u n m r x) x ≤ (t*t) * δ u x y := by
    have h := p3j_sqdist_triangle_bound u (orbit u n m r x) y x
    have hi := SignMask.iso u (orbit u n m r) (StarTail.orbit_pair u n m r) x y
    rw [orbit_fixed u n m r y hy] at hi
    rw [hi,p3g_sqdist_symm u y x,← omegaRealTwo_mul_eq_add,← mul_assoc] at h
    exact h

theorem comparison (p u a : N) (c n m r : TreeN) (ha : u ≠ a)
    (hn : TreeN.PathLE (TurnBound.base a c) n) (hnm : TreeN.PathLE n m) :
    δ p (power p u n m r (U p (a,c))) (U p (a,c)) ≤
      δ a (turn a n m (U a (a,c))) (G a (U a (a,c))) := by
    have hunit : U p (a,c) = R u p (U u (a,c)) := (rebase_unit u p _).symm
    rw [power,rebase_unit p u,hunit,rebase_distance]
    letI : Decidable (OmegaInCone o u a) := omegaConeDecidable u a
    by_cases h : OmegaInCone o u a
    · have hlabels := TreeN.le_of_maxN_le_left hn
      have hr : OmegaSelectedWordReach o u (r248Arity n) a := by
        obtain ⟨w,hw⟩ := h
        rw [← hw]
        apply reach
        rw [hw]
        intro i hi
        exact TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hi)
          (TreeN.le_trans hlabels (TreeN.le_trans (TreeN.le_succ n) (TreeN.le_succ _)))
      have hcn := TreeN.le_of_maxN_le_right hn
      let j : Child (r248Arity n) := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hcn (TreeN.le_succ n))⟩
      let x := U u (a,j.idx)
      let y := P u (Q a n) x
      have hy : turn u n m y = y :=
        common_fixed u a n m hnm ha hr y (omegaHaarCompletion_reminimize_idem u _ _)
      apply TreeR.le_trans (orbit_distance u n m r x y hy)
      change (t*t) * δ u (U u (a,j.idx)) (P u (Q a n) (U u (a,j.idx))) ≤
        δ a (turn a n m (U a (a,j.idx))) (G a (U a (a,j.idx)))
      rw [r73HaarSqDist,r73HaarSqDist,error_vector a n m _ (star_root _ _ _ _),
        omegaHaarCompletion_energy_scale,root_residual u a n j,root_residual a a n j]
      exact TreeR.le_refl _
    · have hzero : δ u (U u (a,c)) (U u (a,c)) = 𝟘 := by
        rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,
          (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl,omegaHaarCompletion_pair_zero_left]
      rw [orbit_fixed u n m r _ (outside_fixed u a n m c h),hzero]
      exact r73_sqDist_nonneg _ _ _

theorem uniform (p a : N) (c k : TreeN) :
    ∃ n₀ : TreeN, ∀ (u : N) (n m r : TreeN), u ≠ a → TreeN.PathLE n₀ n → TreeN.PathLE n m →
      δ p (power p u n m r (U p (a,c))) (U p (a,c)) ≤ ofQ (eps (K := QStar) k) := by
    refine ⟨OtherRoot.threshold a c k,?_⟩
    intro u n m r ha hn hnm
    have hc := TreeN.le_of_maxN_le_right hn
    have hb : TreeN.PathLE (TurnBound.base a c) n :=
      TreeN.maxN_le (TreeN.le_of_maxN_le_left hn) (TreeN.le_of_maxN_le_left hc)
    exact TreeR.le_trans (comparison p u a c n m r ha hb hnm)
      (root_modulus a c k n m hc)

end LocalStar.Rootless.OtherPower
