import Phase3_0177.GenesisOutletReturnFree
import Phase3_0176.GenesisPhaseStationarity
import Phase3_0174.GenesisPairedLateralEntry

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P[" p "]" => omegaHaarCompletion_reminimize p (r249Base p TreeN.zero)
local notation "R[" p "]" => omegaHaarCompletion_residual p (r249Base p TreeN.zero)
local notation "U" => ffOutsideU
local notation "eta" => ffOutsideEta
local notation "d[" p "]" => r249Deep p TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild]
local notation "Ref" => omegaHaarCompletion_reflection
local notation "Read" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy

def ffOutletCoreStep (p : N) (x : H p) : H p := P[p] (U p (P[p] x))

theorem ff_outlet_core_selfAdjoint (p : N) (x y : H p) :
    B p (ffOutletCoreStep p x) y = B p x (ffOutletCoreStep p y) := by
  change B p (P[p] (Ref p (r249Base p o) (Ref p (d[p]) (P[p] x)))) y =
    B p x (P[p] (Ref p (r249Base p o) (Ref p (d[p]) (P[p] y))))
  rw [omegaHaarCompletion_reminimize_reflection,omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reminimize_reflection]

private theorem ffHistory_eta_fixed (p : N) : P[p] (eta p) = eta p :=
  r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild]

theorem ff_outlet_core_eta_eigen (p : N) :
    ffOutletCoreStep p (eta p) = S p ffOutsideDecay (eta p) := by
  unfold ffOutletCoreStep
  have hz : S p (-omegaRealTwo) (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [ffHistory_eta_fixed,ff_outside_eta_step,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    ffHistory_eta_fixed,ff_outside_hidden_dark,hz,
    omegaHaarCompletion_add_zero]

theorem ff_outlet_input_eigenfunctional (p : N) (x : H p) :
    ffOutsideInput p (ffOutletCoreStep p x) = ffOutsideDelay (s o) (ffOutsideInput p x) := by
  change r249CK o [p3daBinaryChild,p3daBinaryChild] * B p (P[p] (ffOutletCoreStep p x)) (eta p) =
    (r249CK o [p3daBinaryChild,p3daBinaryChild] * B p (P[p] x) (eta p)) * ffOutsideDecay
  have he : P[p] (ffOutletCoreStep p x) = ffOutletCoreStep p x :=
    omegaHaarCompletion_reminimize_idem p _ _
  rw [he,ff_outlet_core_selfAdjoint,ff_outlet_core_eta_eigen,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reminimize_selfAdjoint p _ x (eta p),
    ffHistory_eta_fixed,mul_comm ffOutsideDecay,← mul_assoc]

private theorem ffHistory_core_read (p : N) (x : H p) (n : TreeN) :
    P[p] (cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x)) =
      cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x) := by
  cases n with
  | nil => exact omegaHaarCompletion_reminimize_idem p _ _
  | cons u j =>
    cases u
    exact omegaHaarCompletion_reminimize_idem p _ _

theorem ff_outlet_history_core_iteration (p : N) (g : FFOutletGeometry p) (x : H p) (n : TreeN) :
    P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)) =
      cnnaMemory_iter p (ffOutletCoreStep p) n (P[p] x) := by
  rw [ff_outlet_region_iterates_exactly]
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change P[p] (U p (cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x))) =
      ffOutletCoreStep p (cnnaMemory_iter p (ffOutletCoreStep p) n (P[p] x))
    rw [← ih]
    unfold ffOutletCoreStep
    rw [ffHistory_core_read]

theorem ff_outlet_reduced_history_amplitude (p : N) (x : H p) (n : TreeN) :
    ffOutsideInput p (cnnaMemory_iter p (ffOutletCoreStep p) n (P[p] x)) =
      ffOutsideDelay n (ffOutsideInput p x) := by
  induction n with
  | nil =>
    change ffOutsideInput p (P[p] x) = ffOutsideInput p x
    unfold ffOutsideInput
    rw [omegaHaarCompletion_reminimize_idem]
  | cons u n ih =>
    cases u
    change ffOutsideInput p (ffOutletCoreStep p
      (cnnaMemory_iter p (ffOutletCoreStep p) n (P[p] x))) = _
    rw [ff_outlet_input_eigenfunctional,ih]
    rfl

theorem ff_outlet_fresh_history_rank_one (p : N) (g : FFOutletGeometry p) (x : H p) (n : TreeN) :
    R[p] (ffOutletCoupled p g (P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)))) =
      S p (ffOutsideDelay n (ffOutsideInput p x) * -omegaRealTwo) (g.out o) := by
  rw [ff_outlet_first_emission]
  have hs : ffOutsideInput p (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)) =
      ffOutsideInput p (P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x))) := by
    unfold ffOutsideInput
    rw [omegaHaarCompletion_reminimize_idem]
  rw [hs,ff_outlet_history_core_iteration,ff_outlet_reduced_history_amplitude]

theorem ff_outlet_entire_exterior_history_same (p : N) (g : FFOutletGeometry p)
    (x y : H p) (hxy : ffOutsideInput p x = ffOutsideInput p y) (n : TreeN) :
    R[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)) =
      R[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] y)) := by
  have hr (z : H p) : R[p] (P[p] z) = Z p := by
    change omegaHaarCompletion_difference p (P[p] z) (P[p] (P[p] z)) = Z p
    rw [omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  induction n with
  | nil => exact (hr x).trans (hr y).symm
  | cons u n ih =>
    cases u
    change R[p] (ffOutletCoupled p g (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x))) =
      R[p] (ffOutletCoupled p g (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] y)))
    have hd (z : H p) :
        R[p] (ffOutletCoupled p g z) =
          A p (R[p] (ffOutletCoupled p g (P[p] z))) (R[p] (ffOutletCoupled p g (R[p] z))) := by
      conv => lhs; rw [← omegaHaarCompletion_residual_decompose p (r249Base p o) z]
      have hl (a b : H p) : ffOutletCoupled p g (A p a b) =
          A p (ffOutletCoupled p g a) (ffOutletCoupled p g b) := by
        unfold ffOutletCoupled ffOutletStep
        rw [show U p (A p a b) = A p (U p a) (U p b) from
          r247_iter_add_vec p _ _ TreeN.one a b,ff_outlet_rank_add,g.slideAdd]
      rw [hl,cnnaMemory_residual_add]
    rw [hd (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)),
      hd (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] y)),
      ff_outlet_fresh_history_rank_one,ff_outlet_fresh_history_rank_one,hxy,ih]

def ffLateralAgeRead (p : N) (g : FFLateralSite) (n : TreeN) (x : H p) : TreeR QStar :=
  B p (ffLateralOut p g o) (cnnaMemory_iter p (ffLateralLimit p g false) (s n) x)

theorem ff_lateral_age_read_exact (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    ffLateralAgeRead p g n x = B p (ffLateralIn p g n) x := by
  change B p (ffLateralOut p g o) (ffLateralLimit p g false
    (cnnaMemory_iter p (ffLateralLimit p g false) n x)) = _
  rw [ff_lateral_limit_entry_pullback,ff_stationarity_inlet_pullback,TreeN.add_zero]

theorem ff_lateral_two_age_data (p : N) (g : FFLateralSite) (a b : TreeR QStar) :
    let x := A p (S p a (ffLateralIn p g o)) (S p b (ffLateralIn p g (s o)))
    ffLateralAgeRead p g o x = a ∧ ffLateralAgeRead p g (s o) x = b := by
  have hg : ffCycleGram p (ffLateralIn p g) := ff_buffer_arm_gram p g.node g.arity g.inlet
  have hn : (o : TreeN) ≠ s o := by decide
  dsimp only
  constructor
  · rw [ff_lateral_age_read_exact,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      hg.1,hg.2 _ _ hn,mul_one,mul_zero,add_zero]
  · rw [ff_lateral_age_read_exact,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      hg.1,hg.2 _ _ (Ne.symm hn),mul_one,mul_zero,zero_add]

private def ffArityFour : TreeN := s (s o)
private def ffFourChild0 : Child (r248Arity ffArityFour) := ⟨o, TreeN.zero_lt_succ _⟩
private def ffFourChild1 : Child (r248Arity ffArityFour) :=
  ⟨s o, TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_of_lt (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_of_lt (TreeN.lt_succ_self _))))⟩
private def ffFourChild2 : Child (r248Arity ffArityFour) :=
  ⟨s (s o), TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_of_lt (TreeN.lt_succ_self _))⟩
private def ffFourChild3 : Child (r248Arity ffArityFour) := ⟨s (s (s o)), TreeN.lt_succ_self _⟩

def ffFourArmRecordSite : FFPairedLateralSite where
  first := ⟨TreeZ.zeroZ,s o,by decide,[],ffArityFour,ffFourChild0,ffFourChild1,by decide⟩
  secondOut := ffFourChild2
  secondIn := ffFourChild3
  secondSeparate := by decide
  outOut := by decide
  outIn := by decide
  inOut := by decide
  inIn := by decide

private theorem ffPair_scale_at_zero (p : N) (t : TreeR QStar) : S p t (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem ff_paired_fixed_readout_values (p : N) (g : FFPairedLateralSite)
    (a b : TreeR QStar) (n : TreeN) :
    let x := A p (S p a (ffLateralIn p g.first o)) (S p b (ffLateralIn p g.second o))
    let y := cnnaMemory_iter p (ffPairedLateralStep p g) (s n) x
    ffPairedLateralCut p g x = Z p ∧
      Read p (ffComplexCut g.first) y = S p a (ffLateralOut p g.first n) ∧
      Read p (ffComplexCut g.second) y = S p b (ffLateralOut p g.second n) := by
  dsimp only
  have d11 : Read p (ffComplexCut g.first) (ffLateralIn p g.first o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.first.inlet g.first.separate o
  have d12 : Read p (ffComplexCut g.first) (ffLateralIn p g.second o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.secondIn g.outIn o
  have d21 : Read p (ffComplexCut g.second) (ffLateralIn p g.first o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.secondOut g.first.inlet (Ne.symm g.inOut) o
  have d22 : Read p (ffComplexCut g.second) (ffLateralIn p g.second o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.secondOut g.secondIn g.secondSeparate o
  rw [ff_paired_lateral_retained_coefficients]
  refine ⟨?_,?_,?_⟩
  · unfold ffPairedLateralCut
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      d11,d12,d21,d22,ffPair_scale_at_zero,omegaHaarCompletion_zero_add]
  · have hs : Read p (ffComplexCut g.first) (ffLateralOut p g.first n) = ffLateralOut p g.first n :=
      ff_buffer_read_same p g.first.node g.first.arity g.first.out n
    have hc : Read p (ffComplexCut g.first) (ffLateralOut p g.second n) = Z p :=
      ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.secondOut g.outOut n
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hs,hc,ffPair_scale_at_zero,omegaHaarCompletion_add_zero]
  · have hs : Read p (ffComplexCut g.second) (ffLateralOut p g.second n) = ffLateralOut p g.second n :=
      ff_buffer_read_same p g.first.node g.first.arity g.secondOut n
    have hc : Read p (ffComplexCut g.second) (ffLateralOut p g.first n) = Z p :=
      ff_buffer_read_cross p g.first.node g.first.arity g.secondOut g.first.out (Ne.symm g.outOut) n
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hs,hc,ffPair_scale_at_zero,omegaHaarCompletion_zero_add]

theorem ff_four_arm_permanent_energy_labels (p : N) (a b : TreeR QStar) (n : TreeN) :
    let g := ffFourArmRecordSite
    let x := A p (S p a (ffLateralIn p g.first o)) (S p b (ffLateralIn p g.second o))
    let y := cnnaMemory_iter p (ffPairedLateralStep p g) (s n) x
    ffPairedLateralCut p g x = Z p ∧
      En p (Read p (ffComplexCut g.first) y) = a*a ∧
      En p (Read p (ffComplexCut g.second) y) = b*b := by
  let g := ffFourArmRecordSite
  obtain ⟨hd,h₁,h₂⟩ := ff_paired_fixed_readout_values p g a b n
  refine ⟨hd,?_,?_⟩
  · rw [h₁,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
      show B p (ffLateralOut p g.first n) (ffLateralOut p g.first n) = 𝟙 from
        (ff_buffer_arm_gram p g.first.node g.first.arity g.first.out).1 n,mul_one]
  · rw [h₂,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
      show B p (ffLateralOut p g.second n) (ffLateralOut p g.second n) = 𝟙 from
        (ff_buffer_arm_gram p g.second.node g.second.arity g.second.out).1 n,mul_one]

theorem ff_paired_output_ranges_invariant (p : N) (g : FFPairedLateralSite) (x : H p) :
    (Read p (ffComplexCut g.first) x = x →
      Read p (ffComplexCut g.first) (ffPairedLateralStep p g x) = ffPairedLateralStep p g x) ∧
    (Read p (ffComplexCut g.second) x = x →
      Read p (ffComplexCut g.second) (ffPairedLateralStep p g x) = ffPairedLateralStep p g x) := by
  constructor
  · intro hx
    have hh := ff_lateral_limit_outgoing p g.first x hx
    have hf : ffLateralLimit p g.second false (ffLateralLimit p g.first false x) =
        ffLateralLimit p g.first false x := by
      have ht := ff_lateral_other_cut_fixed p g.second false g.first.out g.outOut g.outIn
        (ffLateralLimit p g.first false x)
      change ffLateralLimit p g.second false
        (Read p (ffComplexCut g.first) (ffLateralLimit p g.first false x)) =
        Read p (ffComplexCut g.first) (ffLateralLimit p g.first false x) at ht
      rw [hh] at ht
      exact ht
    unfold ffPairedLateralStep
    rw [hf]
    exact hh
  · intro hx
    have hf : ffLateralLimit p g.first false x = x := by
      have ht := ff_lateral_other_cut_fixed p g.first false g.secondOut
        (Ne.symm g.outOut) (Ne.symm g.inOut) x
      change ffLateralLimit p g.first false (Read p (ffComplexCut g.second) x) =
        Read p (ffComplexCut g.second) x at ht
      rw [hx] at ht
      exact ht
    unfold ffPairedLateralStep
    rw [hf]
    exact ff_lateral_limit_outgoing p g.second x hx

theorem ff_four_arm_emission_independent (p : N) :
    let g := ffFourArmRecordSite
    let x := ffPairedEntry p g (ffLateralIn p g.first o)
    let y := ffPairedEntry p g (ffLateralIn p g.second o)
    B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ B p x y = 𝟘 := by
  let g := ffFourArmRecordSite
  obtain ⟨h₁,h₂,hn₁,hn₂,ho⟩ := ff_paired_entry_two_independent_modes p g
  change B p (ffPairedEntry p g (ffLateralIn p g.first o)) (ffPairedEntry p g (ffLateralIn p g.first o)) = 𝟙 ∧
    B p (ffPairedEntry p g (ffLateralIn p g.second o)) (ffPairedEntry p g (ffLateralIn p g.second o)) = 𝟙 ∧
    B p (ffPairedEntry p g (ffLateralIn p g.first o)) (ffPairedEntry p g (ffLateralIn p g.second o)) = 𝟘
  rw [h₁,h₂]
  exact ⟨hn₁,hn₂,ho⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outlet_core_selfAdjoint
#print axioms LocalStar.Rootless.ff_outlet_core_eta_eigen
#print axioms LocalStar.Rootless.ff_outlet_input_eigenfunctional
#print axioms LocalStar.Rootless.ff_outlet_history_core_iteration
#print axioms LocalStar.Rootless.ff_outlet_reduced_history_amplitude
#print axioms LocalStar.Rootless.ff_outlet_fresh_history_rank_one
#print axioms LocalStar.Rootless.ff_outlet_entire_exterior_history_same
#print axioms LocalStar.Rootless.ff_lateral_age_read_exact
#print axioms LocalStar.Rootless.ff_lateral_two_age_data
#print axioms LocalStar.Rootless.ffFourArmRecordSite
#print axioms LocalStar.Rootless.ff_paired_fixed_readout_values
#print axioms LocalStar.Rootless.ff_four_arm_permanent_energy_labels
#print axioms LocalStar.Rootless.ff_paired_output_ranges_invariant
#print axioms LocalStar.Rootless.ff_four_arm_emission_independent
