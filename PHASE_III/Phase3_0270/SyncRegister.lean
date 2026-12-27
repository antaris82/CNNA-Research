import Phase3_0270.SyncOmega

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype.SyncOmega
namespace CNNA.PaperEPrototype.SyncRegister

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "g" => apparatus
local notation "mouth" => (ffBufferRead apparatus.node apparatus.arity apparatus.out)
local notation "other" => (ffRecordForeign g u)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "R" => omegaHaarCompletion_rebase
local notation "U" => omegaHaarCompletion_responseStep
local notation "I" => omegaHaarCompletion_responseIterate
local notation "neg" => omegaHaarCompletion_neg
local notation "L" => ffLateralLimit
local notation "M" => ffDRPRecordAdvance
local notation "W" => ffDRPProtectedRounds
local notation "C" => ffDRPRegisterCut
local notation "T" => marker

private theorem reanchor (p : N) : T p =
    R apparatus.node p (r249Eval apparatus.node o [apparatus.inlet,apparatus.out] apparatus.out) := by
  let v := omegaStep o (mouth).root u
  let V := r249Eval v o [] apparatus.out
  have ha (t : N) (w : R248Word o) (h : omegaSelectedWordNode o t w = v) :
      r249Eval t o w apparatus.out = R v t V := by
    change r228Block t (r249Base t o) w (r249Amplitude o apparatus.out) =
      r248Ancestor t v o (r249Amplitude o apparatus.out)
    rw [r228_block_reanchor _ _ _ _ (r249_amp_balanced _ apparatus.out),h,
      r249_ancestor_rebase t v o _ (r249_amp_balanced o apparatus.out)]
  change R (mouth).root p (r249Eval (mouth).root o [apparatus.inlet] apparatus.out) = _
  rw [ha (mouth).root [apparatus.inlet] rfl,ha apparatus.node [apparatus.inlet,apparatus.out] rfl,omegaHaarCompletion_rebase_comp,
    omegaHaarCompletion_rebase_comp]

private theorem out_dark (p : N) (j : TreeN) :
    B p (ffLateralOut p g j) (T p) = 𝟘 := by
  rw [reanchor]
  change B p (R apparatus.node p (r249Eval apparatus.node o (ffBufferWord o apparatus.out j).tail apparatus.out)) _ = _
  erw [r252_rebase_pair]
  apply r249_block_pair_distinct _ _ _ _ _ _ (r249_amp_balanced _ apparatus.out) (r249_amp_balanced _ apparatus.out)
  intro h
  cases j with
  | nil => cases h
  | cons d n =>
    cases d
    change (apparatus.out :: (ffBufferWord o apparatus.out n).tail) = (apparatus.inlet :: [apparatus.out]) at h
    exact apparatus.separate (congrArg Child.idx (List.cons.inj h).1)

private theorem dark (p : N) (v : FFLateralSite) (h : v.node = apparatus.node)
    (c : Child (r248Arity v.arity)) (hc : c.idx ≠ apparatus.out.idx) :
    P p (ffBufferRead v.node v.arity c) (T p) = Z p := by
  rw [← marker_fixed p]
  apply omegaHaarCompletion_reminimize_disjoint_zero
  apply r188SeparatedCones_disjoint
  rw [h]
  exact omega_distinct_child_cones o apparatus.node _ _ hc

private theorem off (p : N) (v : FFLateralSite) (h : v.node = apparatus.node)
    (c : Child (r248Arity v.arity)) (hc : c.idx ≠ apparatus.out.idx) (j : TreeN) :
    B p (ffBufferMode p v.node v.arity (ffBufferWord v.arity c j)) (T p) = 𝟘 := by
  have hh : P p (ffBufferRead v.node v.arity c) (ffBufferMode p v.node v.arity (ffBufferWord v.arity c j)) =
      ffBufferMode p v.node v.arity (ffBufferWord v.arity c j) := ff_buffer_read_same p v.node v.arity c j
  rw [← hh,omegaHaarCompletion_reminimize_selfAdjoint,dark p _ h _ hc,
    omegaHaarCompletion_pair_zero_right]

private theorem in_dark (p : N) (j : TreeN) :
    B p (ffLateralIn p g j) (T p) = 𝟘 :=
  off p g rfl apparatus.inlet (Ne.symm apparatus.separate) j

theorem register_dark (p : N) (i : Bool) : P p (C g i) (T p) = Z p := by
  cases i
  · exact dark p (ffDRPRegisterSite g).first rfl _ (by decide)
  · exact dark p (ffDRPRegisterSite g).second rfl _ (by decide)

private theorem lane_off (p : N) (i : Bool) :
    L p (ffDRPRegisterLane g i) false (T p) = T p := by
  apply ff_lateral_limit_off_bank
  intro j
  cases i
  · exact ⟨off p (ffDRPRegisterSite g).first rfl _ (by decide) j,
      off p (ffDRPRegisterSite g).first rfl _ (by decide) j⟩
  · exact ⟨off p (ffDRPRegisterSite g).second rfl _ (by decide) j,
      off p (ffDRPRegisterSite g).second rfl _ (by decide) j⟩

theorem advance_scaled (p : N) (d : F) :
    M p g u (S p d (T p)) = S p (-d) (T p) := by
  have ha : L p g false (T p) = T p :=
    ff_lateral_limit_off_bank p g false _ (fun j => ⟨out_dark p j,in_dark p j⟩)
  have he : U p mouth other (S p d (T p)) = S p (-d) (T p) := by
    have hh : U p mouth other (S p d (T p)) = S p d (U p mouth other (T p)) :=
      r247_iter_scale p mouth other u (T p) d
    rw [hh,eigen]
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul]
  change L p (ffDRPRegisterLane g true) false (L p (ffDRPRegisterLane g false) false
    (L p g false (U p mouth other (S p d (T p))))) = _
  rw [he,ff_lateral_limit_scale,ff_lateral_limit_scale,ff_lateral_limit_scale,
    ha,lane_off,lane_off]

theorem advance_flip (p : N) (x : H p) :
    B p (T p) (M p g u x) = -B p (T p) x := by
  have hh := ff_drp_record_advance_isometry p g u (S p 𝟙 (T p)) x
  rw [advance_scaled,omegaHaarCompletion_pair_scale_left,neg_mul,one_mul,
    omegaHaarCompletion_scale_one] at hh
  rw [← hh,neg_neg]

private theorem register_off (p : N) (i : Bool) (j : TreeN) :
    B p (ffDRPRegisterMode p g i j) (T p) = 𝟘 := by
  have hh : P p (C g i) (ffDRPRegisterMode p g i j) = ffDRPRegisterMode p g i j :=
    ff_buffer_read_same p (ffDRPRegisterLane g i).node (ffDRPRegisterLane g i).arity
      (ffDRPRegisterLane g i).out j
  rw [← hh,omegaHaarCompletion_reminimize_selfAdjoint,register_dark,
    omegaHaarCompletion_pair_zero_right]

private theorem swap_off (p : N) (i : Bool) (d : F) :
    ffDRPNormTwoSwap p (ffDRPPacket p g o i) (ffDRPRegisterPacket p g i o)
      (S p d (T p)) = S p d (T p) := by
  have hh : B p (D p (ffDRPPacket p g o i) (ffDRPRegisterPacket p g i o)) (T p) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_left,ffDRPPacket,ffDRPRegisterPacket,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left,out_dark,out_dark,register_off,register_off,
      mul_zero,add_zero,neg_zero,add_zero]
  rw [ffDRPNormTwoSwap,omegaHaarCompletion_pair_scale_right,hh,mul_zero,mul_zero,
    omegaHaarCompletion_scale_zero]
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    neg_zero,add_zero]

theorem writer_fixed (p : N) (d : F) :
    ffDRPWriteRegisters p g (S p d (T p)) = S p d (T p) := by
  rw [ffDRPWriteRegisters,swap_off,swap_off]

theorem writer_read (p : N) (x : H p) :
    B p (T p) (ffDRPWriteRegisters p g x) = B p (T p) x := by
  have hh := ff_drp_writer_isometry p g rfl (S p 𝟙 (T p)) x
  rwa [writer_fixed,omegaHaarCompletion_scale_one] at hh

theorem protected_fixed (p : N) (d : F) (n : TreeN) :
    W p g u (S p d (T p)) n = S p d (T p) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change W p g u _ (s n) = _
    rw [ff_drp_protected_rounds_succ,ih,ffDRPProtectedRound,writer_fixed,advance_scaled,
      advance_scaled,neg_neg]

theorem protected_invariant (p : N) (x : H p) (n : TreeN) :
    B p (T p) (W p g u x n) = B p (T p) x := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change B p (T p) (W p g u x (s n)) = _
    rw [ff_drp_protected_rounds_succ,ffDRPProtectedRound,advance_flip,advance_flip,
      neg_neg,writer_read,ih]

theorem register_identical (p : N) (x : H p) (d : F) (n : TreeN) (i : Bool) :
    P p (C g i) (W p g u (A p x (S p d (T p))) n) =
    P p (C g i) (W p g u x n) := by
  rw [ff_drp_protected_rounds_add,protected_fixed,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale,register_dark,omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_add_zero]

theorem unmarked_source (p : N) (a b : F) (n : TreeN) :
    B p (T p) (W p g u (ffDRPSourceOnly p g u a b) n) = 𝟘 := by
  have hh (j : TreeN) (xs : List F) : B p (ffDRPTrain p g j xs) (T p) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons c xs ih =>
      rw [ffDRPTrain,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        in_dark,mul_zero,zero_add,ih]
  rw [protected_invariant,omegaHaarCompletion_pair_comm,ffDRPSourceOnly,ffDRPState,
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
    omegaHaarCompletion_zero_add,ffDRPBank,omegaHaarCompletion_add_zero,hh]

end CNNA.PaperEPrototype.SyncRegister
