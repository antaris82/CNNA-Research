import Phase3_0188.GenesisDRPSiblingRecord

open CSR CRing TField TreeR
namespace LocalStar.Rootless.PaperFSequential

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "S" => omegaHaarCompletion_scale

section SiblingWriter

variable (p : N) (a b : F)

local notation "src" => ffDRPSiblingState p a b
local notation "mode" => ffDRPSiblingPrecursor p
local notation "cut" => ffDRPSiblingRecordCut p
local notation "post" => fun n => cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) src
local notation "bin" => fun n => ffLateralOut p (ffDRPSiblingSideSite p) (s n)
local notation "rem" => ffDRPSiblingRemainder p src

theorem sibling_read_after (n : TreeN) (v : H p) :
    B p v (post n) = (B p v src + -(B p mode src * B p v mode)) +
      B p mode src * B p v (bin n) := by
  dsimp only
  rw [ff_drp_sibling_record_orbit, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right, ffDRPSiblingRemainder,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right]

theorem sibling_read_after_dark_bin (n : TreeN) (v : H p)
    (hbin : B p v (bin n) = 𝟘) :
    B p v (post n) = B p v src + -(B p mode src * B p v mode) := by
  rw [sibling_read_after p a b n v, hbin, mul_zero, add_zero]

theorem sibling_read_energy_after (n : TreeN) (v : H p)
    (hbin : B p v (bin n) = 𝟘) :
    let c := B p v src + -(B p mode src * B p v mode)
    E p (S p (B p v (post n)) v) = (c*c) * E p v := by
  dsimp only
  rw [omegaHaarCompletion_energy_scale, sibling_read_after_dark_bin p a b n v hbin]

theorem sibling_orthogonal_read_preserved (n : TreeN) (v : H p)
    (hbin : B p v (bin n) = 𝟘) (hv : B p v mode = 𝟘) :
    B p v (post n) = B p v src ∧
      E p (S p (B p v (post n)) v) = E p (S p (B p v src) v) := by
  have hp := sibling_read_after_dark_bin p a b n v hbin
  rw [hv, mul_zero, neg_zero, add_zero] at hp
  exact ⟨hp, congrArg (fun c => E p (S p c v)) hp⟩

theorem sibling_register_residual (n : TreeN) : R p cut (post n) = rem := by
  have hs : A p (P p cut (post n)) rem = post n := by
    calc
      _ = A p (S p (B p mode src) (bin n)) rem := by rw [ff_drp_sibling_fixed_record]
      _ = A p rem (S p (B p mode src) (bin n)) := omegaHaarCompletion_add_comm p _ _
      _ = post n := (ff_drp_sibling_record_orbit p a b n).symm
  apply omegaHaarCompletion_pair_ext p
  intro v
  have he := congrArg (B p v) ((omegaHaarCompletion_residual_decompose p cut (post n)).trans hs.symm)
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right] at he
  exact add_left_cancel he

theorem sibling_register_pythagoras (n : TreeN) :
    E p (post n) = (B p mode src)*(B p mode src) + E p rem := by
  rw [omegaHaarCompletion_reminimize_pythagoras p cut (post n), sibling_register_residual p a b n,
    ff_drp_sibling_fixed_record_energy]

theorem sibling_matched_read_dark (n : TreeN) :
    B p mode (post n) = 𝟘 ∧ E p (S p (B p mode (post n)) mode) = 𝟘 := by
  let g := ffDRPSiblingSideSite p
  have hf : P p cut (bin n) = bin n :=
    ff_buffer_read_same p g.node g.arity g.out (s n)
  have hs : B p (bin n) src = 𝟘 := by
    calc
      _ = B p (P p cut (bin n)) src := by rw [hf]
      _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,
        ff_drp_sibling_source_record_dark, omegaHaarCompletion_pair_zero_right]
  have hr := omegaHaarCompletion_reminimize_residual_pair_zero p cut (post n) (bin n)
  rw [hf, sibling_register_residual p a b n, ffDRPSiblingRemainder,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right, hs, zero_add] at hr
  have hc : -(-(B p mode src * B p (bin n) mode)) = -(𝟘 : F) :=
    congrArg (fun c : F => -c) hr
  rw [neg_neg, neg_zero] at hc
  have hz : B p mode src * B p mode (bin n) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm p mode (bin n)]
    exact hc
  have hp := sibling_read_after p a b n mode
  rw [ff_drp_sibling_precursor_unit, mul_one, add_neg_cancel, hz, zero_add] at hp
  refine ⟨hp, ?_⟩
  rw [omegaHaarCompletion_energy_scale, hp, zero_mul (𝟘 : F), zero_mul (E p mode)]

end SiblingWriter

#print axioms sibling_read_after
#print axioms sibling_read_after_dark_bin
#print axioms sibling_read_energy_after
#print axioms sibling_orthogonal_read_preserved
#print axioms sibling_register_residual
#print axioms sibling_register_pythagoras
#print axioms sibling_matched_read_dark

end LocalStar.Rootless.PaperFSequential
