import Phase3_0174.GenesisPairedLateralEntry
import Phase3_0174.GenesisLocalComplexCut

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "P" => omegaHaarCompletion_reminimize

private theorem ff_parallel_diff_reconstruct (p : N) (x y : H p) : A p x (D p y x) = y := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    ← add_assoc,add_comm (B p z x) (B p z y),add_assoc,add_neg_cancel,add_zero]

private theorem ff_parallel_foreign_mode_pair (p : N) (g : FFLateralSite) (x u : H p)
    (h : L p g true u = u) : B p u (D p (L p g false x) x) = 𝟘 := by
  have he := ff_lateral_limit_adjoint p g true u x
  change B p (L p g true u) x = B p u (L p g false x) at he
  rw [h] at he
  rw [omegaHaarCompletion_pair_difference_right,← he,add_neg_cancel]

theorem ff_lateral_commute_mutual_fixed (p : N) (g h : FFLateralSite)
    (hg : ∀ j, L p h true (X p g j) = X p g j ∧ L p h true (Y p g j) = Y p g j)
    (hh : ∀ j, L p g true (X p h j) = X p h j ∧ L p g true (Y p h j) = Y p h j)
    (x : H p) : L p g false (L p h false x) = L p h false (L p g false x) := by
  have h₁ : L p g false (D p (L p h false x) x) = D p (L p h false x) x := by
    apply ff_lateral_limit_off_bank
    intro j
    exact ⟨ff_parallel_foreign_mode_pair p h x _ (hg j).1,ff_parallel_foreign_mode_pair p h x _ (hg j).2⟩
  have h₂ : L p h false (D p (L p g false x) x) = D p (L p g false x) x := by
    apply ff_lateral_limit_off_bank
    intro j
    exact ⟨ff_parallel_foreign_mode_pair p g x _ (hh j).1,ff_parallel_foreign_mode_pair p g x _ (hh j).2⟩
  calc
    L p g false (L p h false x) = L p g false (A p x (D p (L p h false x) x)) :=
      congrArg (L p g false) (ff_parallel_diff_reconstruct p x _).symm
    _ = A p (L p g false x) (D p (L p h false x) x) := by rw [ff_lateral_limit_add,h₁]
    _ = A p (L p h false x) (D p (L p g false x) x) := by
      apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        ← add_assoc,← add_assoc,add_comm (B p z (L p g false x)) (B p z (L p h false x))]
    _ = L p h false (A p x (D p (L p g false x) x)) := by rw [ff_lateral_limit_add,h₂]
    _ = L p h false (L p g false x) := congrArg (L p h false) (ff_parallel_diff_reconstruct p x _)

private theorem ff_parallel_foreign_arm_fixed (p : N) (g : FFLateralSite) (r : Bool)
    (c : Child (r248Arity g.arity)) (hc : c.idx ≠ g.out.idx) (hd : c.idx ≠ g.inlet.idx)
    (j : TreeN) : L p g r (ffBufferMode p g.node g.arity (ffBufferWord g.arity c j)) =
      ffBufferMode p g.node g.arity (ffBufferWord g.arity c j) := by
  let u := ffBufferMode p g.node g.arity (ffBufferWord g.arity c j)
  have hf : P p (ffBufferRead g.node g.arity c) u = u := ff_buffer_read_same p g.node g.arity c j
  change L p g r u = u
  exact (congrArg (L p g r) hf).symm.trans ((ff_lateral_other_cut_fixed p g r c hc hd u).trans hf)

theorem ff_paired_limits_commute (p : N) (g : FFPairedLateralSite) (x : H p) :
    L p g.first false (L p g.second false x) = L p g.second false (L p g.first false x) := by
  apply ff_lateral_commute_mutual_fixed
  · intro j
    exact ⟨ff_parallel_foreign_arm_fixed p g.second true g.first.out g.outOut g.outIn j,
      ff_parallel_foreign_arm_fixed p g.second true g.first.inlet g.inOut g.inIn j⟩
  · intro j
    exact ⟨ff_parallel_foreign_arm_fixed p g.first true g.secondOut (Ne.symm g.outOut) (Ne.symm g.inOut) j,
      ff_parallel_foreign_arm_fixed p g.first true g.secondIn (Ne.symm g.outIn) (Ne.symm g.inIn) j⟩

#print axioms LocalStar.Rootless.ff_lateral_commute_mutual_fixed
#print axioms LocalStar.Rootless.ff_paired_limits_commute

end LocalStar.Rootless
