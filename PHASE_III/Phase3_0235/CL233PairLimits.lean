import Phase3_0232.CL230MaskLimit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PairLimits

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "plus" => omegaHaarCompletion_add
local notation "s" => TreeN.succ
local notation "pin" => omegaHaarNamedEnergyCompletion_pinned

theorem fixed (p : N) (x : H p) : OmegaHaarCompletionConverges p (fun _ => x) x := by
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro k
    refine ⟨TreeN.zero,fun n _ => ?_⟩
    rw [← r86C_haarDist_square,(r86C_haarDist_zero_iff p _ _).mpr rfl,zero_mul]
    exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)

theorem energy (p : N) (X : TreeN → H p) (x : H p) (hx : OmegaHaarCompletionConverges p X x) :
    TreeR.ConvergesTo (fun n => E p (X n)) (E p x) := by
    induction x using Quotient.ind with
    | _ y =>
      exact omegaPinnedRealStrong_supData_energy_converges
        (fun n => pin p (X n)) (omegaHaarNamedEnergyLimit p y) hx
        (fun n => E p (X n)) (fun n => omegaHaarCompletion_energy_exact p (X n))
        (omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p y))

theorem summed (p : N) (X Y : TreeN → H p) (x y : H p)
    (hx : OmegaHaarCompletionConverges p X x) (hy : OmegaHaarCompletionConverges p Y y) :
    OmegaHaarCompletionConverges p (fun n => plus p (X n) (Y n)) (plus p x y) := by
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hx (s (s k))
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hy (s (s k))
    refine ⟨TreeN.maxN i j,?_⟩
    intro n hn
    apply TreeR.le_trans (p3h_sqdist_add_bound p _ _ _ _)
    rw [← omegaRealFourEps_shift k]
    exact TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hi n (TreeN.le_of_maxN_le_left hn)))
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hj n (TreeN.le_of_maxN_le_right hn)))

theorem both (p : N) (X Y : TreeN → H p) (x y : H p)
    (hx : OmegaHaarCompletionConverges p X x) (hy : OmegaHaarCompletionConverges p Y y) :
    TreeR.ConvergesTo (fun n => B p (X n) (Y n)) (B p x y) := by
    have hs := energy p _ _ (summed p X Y x y hx hy)
    exact TreeR.converges_mul (omegaRealConverges_constant (ofQ omegaHalfQ))
      (TreeR.converges_add (TreeR.converges_add hs (TreeR.converges_neg (energy p X x hx)))
        (TreeR.converges_neg (energy p Y y hy)))

theorem pair (p : N) (A : TreeN → H p → H p) (V : H p → H p)
    (ha : ∀ i x y, B p (A i x) (A i y) = B p x y) (h : MaskLimit.Strong p A V)
    (x y : H p) : B p (V x) (V y) = B p x y := by
    have hh := both p _ _ _ _ (h x) (h y)
    rw [show (fun n => B p (A n x) (A n y)) = fun _ : TreeN => B p x y from funext (fun n => ha n x y)] at hh
    exact TreeR.limit_unique hh (omegaRealConverges_constant _)

end LocalStar.Rootless.PairLimits
