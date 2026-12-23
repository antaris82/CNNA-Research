import DisjointPhaseLayout
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.DotDetectorPairTap CNNA.DotExclusiveSeedBudget
namespace CNNA.DotExclusiveProjectionBudget
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "Rest" => omegaHaarCompletion_residual
local notation "Z" => omegaHaarCompletion_zero
local notation "norm" => r85D_energyNorm

theorem two_projection_budget (p : N) (a b : OmegaHaarAnchorIndex)
    (h : ∀ x, P p b (P p a x) = Z p) (x : H p) :
    E p (P p a x)+E p (P p b x) ≤ E p x := by
    have hh := congrArg (P p b) (omegaHaarCompletion_residual_decompose p a x)
    rw [omegaHaarCompletion_reminimize_add,h,omegaHaarCompletion_zero_add] at hh
    have he := omegaHaarCompletion_reminimize_energy_le p b (Rest p a x)
    rw [hh] at he
    rw [omegaHaarCompletion_reminimize_pythagoras p a x]
    exact TreeR.add_le_add_left _ he

theorem norm_gap (p : N) (x y : H p) (a b : F)
    (hab : a ≤ b) (hx : b ≤ norm p x) (hy : norm p y ≤ a) :
    sq (b+ -a) ≤ E p (D p x y) := by
    have hd := r87C_difference_chain p x y (Z p)
    rw [p3gp_difference_zero_right,p3gp_difference_zero_right] at hd
    have ht := r85D_energyNorm_triangle p (D p x y) y
    rw [← hd] at ht
    have hh := TreeR.le_trans hx (TreeR.le_trans ht (TreeR.add_le_add_left _ hy))
    have hg := TreeR.add_le_add_right (-a) hh
    rw [add_assoc,add_neg_cancel,add_zero] at hg
    have hn := TreeR.add_le_add_right (-a) hab
    rw [add_neg_cancel] at hn
    have h₀ := r85D_energyNorm_nonneg p (D p x y)
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hn hg
    have h₂ := TreeR.mul_le_mul_of_nonneg_left h₀ hg
    rw [mul_comm (norm p (D p x y)) (b+ -a)] at h₂
    have hs := TreeR.le_trans h₁ h₂
    rw [r85D_energyNorm_square] at hs
    exact hs

theorem opposite_projection_budget (p : N) (T : H p → H p)
    (ht : ∀ x y, B p (T x) (T y)=B p x y) (l r : OmegaHaarAnchorIndex)
    (h : ∀ x, P p r (P p l x) = Z p) (x y : H p)
    (a b : F) (hab : a ≤ b)
    (hxl : b ≤ norm p (P p l (T x))) (hxr : norm p (P p r (T x)) ≤ a)
    (hyl : norm p (P p l (T y)) ≤ a) (hyr : b ≤ norm p (P p r (T y))) :
    sq (b+ -a)+sq (b+ -a) ≤ E p (D p x y) := by
    have h₁ := norm_gap p (P p l (T x)) (P p l (T y)) a b hab hxl hyl
    have h₂ := norm_gap p (P p r (T y)) (P p r (T x)) a b hab hyr hxr
    have he : E p (D p (P p r (T y)) (P p r (T x))) =
              E p (D p (P p r (T x)) (P p r (T y))) := by
      rw [r87C_difference_swap,r87C_energy_neg]
    rw [he,← omegaHaarCompletion_reminimize_difference] at h₂
    rw [← omegaHaarCompletion_reminimize_difference] at h₁
    have hb := two_projection_budget p l r h (D p (T x) (T y))
    rw [pair_distance p T ht] at hb
    exact TreeR.le_trans (TreeR.add_le_add h₁ h₂) hb

theorem both_record_cuts_budget {p : N} {c : Site} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p c z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (n : TreeN) (r u : H p) (a b : F) (hab : a ≤ b) :
    let W := recordStep p c T j k
    let x := travel W (A p r u) n
    let y := travel W (D p r u) n
    let l := ffBufferRead c.g.first.node c.g.first.arity c.g.first.out
    let rcut := ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut
    b ≤ norm p (P p l x) → norm p (P p rcut x) ≤ a →
      norm p (P p l y) ≤ a → b ≤ norm p (P p rcut y) →
      sq (b+ -a) ≤ (𝟙+𝟙)*E p u := by
    dsimp only
    intro hxl hxr hyl hyr
    have hp := cycle_pair p (recordStep p c T j k) (recordStep_pair p c T j k (native_pair h hz hv)) n
    have hzero : ∀ x, P p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut)
        (P p (ffBufferRead c.g.first.node c.g.first.arity c.g.first.out) x) = Z p := by
      intro x
      exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ x
        (cnna111_sibling_anchors_disjoint c.g.first.node c.g.first.arity c.g.secondOut.idx c.g.first.out.idx (Ne.symm c.g.outOut))
    have hc := opposite_projection_budget p (fun x => travel (recordStep p c T j k) x n)
        hp _ _ hzero (A p r u) (D p r u) a b hab hxl hxr hyl hyr
    rw [seed_difference,omegaHaarCompletion_energy_scale] at hc
    have he : (𝟙+𝟙)*sq (b+ -a) = sq (b+ -a)+sq (b+ -a) := by
      rw [right_distrib,one_mul]
    rw [← he,mul_assoc] at hc
    apply TreeR.le_of_not_lt
    intro hn
    have h₀ : (𝟘 : F) < 𝟙+𝟙 := by
      have hh := TreeR.add_le_add_right (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [zero_add] at hh
      exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one hh
    exact TreeR.not_lt_of_le hc (TreeR.mul_lt_mul_of_pos_left h₀ hn)

end CNNA.DotExclusiveProjectionBudget
