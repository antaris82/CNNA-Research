import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TreeR
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "W" => ffDRPProtectedRounds
local notation "X" => ffDRPSourceOnly
local notation "ord" => (s (s TreeN.two))

def ffDRPReverseAdvance (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
    let site := ffDRPRegisterSite g
    omegaHaarCompletion_responseStep p (ffRecordForeign g f) (ffBufferRead g.node g.arity g.out)
        (L p g true (L p site.first true (L p site.second true x)))

def ffDRPReverseWriter (p : N) (g : FFLateralSite) (x : H p) : H p :=
    ffDRPNormTwoSwap p (ffDRPPacket p g o false) (ffDRPRegisterPacket p g false o)
        (ffDRPNormTwoSwap p (ffDRPPacket p g o true) (ffDRPRegisterPacket p g true o) x)

def ffDRPReverseRound (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
    ffDRPReverseWriter p g (ffDRPReverseAdvance p g f (ffDRPReverseAdvance p g f x))

def ffDRPReverseRounds (p : N) (g : FFLateralSite) (f : TreeN) : TreeN → H p → H p
    | [], x => x
    | _ :: n, x => ffDRPReverseRounds p g f n (ffDRPReverseRound p g f x)

theorem ff_drp_record_advance_native_adjoint (p : N) (g : FFLateralSite) (f : TreeN)
    (x y : H p) : B p (ffDRPRecordAdvance p g f x) y = B p x (ffDRPReverseAdvance p g f y) := by
    unfold ffDRPRecordAdvance ffPairedLateralStep ffRecordMixedStep ffDRPReverseAdvance
    rw [ff_lateral_limit_adjoint,ff_lateral_limit_adjoint,ff_lateral_limit_adjoint,
        omegaHaarCompletion_responseStep_reverseAdjoint]
    rfl

theorem ff_drp_writer_native_adjoint (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPWriteRegisters p g x) y = B p x (ffDRPReverseWriter p g y) := by
    unfold ffDRPWriteRegisters ffDRPReverseWriter
    rw [ff_drp_norm_two_swap_selfadjoint,ff_drp_norm_two_swap_selfadjoint]

theorem ff_drp_protected_round_native_adjoint (p : N) (g : FFLateralSite) (f : TreeN)
    (x y : H p) : B p (ffDRPProtectedRound p g f x) y = B p x (ffDRPReverseRound p g f y) := by
    unfold ffDRPProtectedRound ffDRPReverseRound
    rw [ff_drp_record_advance_native_adjoint,ff_drp_record_advance_native_adjoint,ff_drp_writer_native_adjoint]

theorem ff_drp_protected_rounds_native_adjoint (p : N) (g : FFLateralSite) (f : TreeN)
    (n : TreeN) (x y : H p) : B p (W p g f x n) y = B p x (ffDRPReverseRounds p g f n y) := by
    induction n generalizing y with
    | nil => rfl
    | cons k n ih =>
        cases k
        change B p (ffDRPProtectedRound p g f (W p g f x n)) y =
            B p x (ffDRPReverseRounds p g f n (ffDRPReverseRound p g f y))
        rw [ff_drp_protected_round_native_adjoint,ih]

theorem ff_drp_reverse_protected_rounds_left_inverse (p : N) (g : FFLateralSite)
    (h : g.arity = o) (f : TreeN) (n : TreeN) (x : H p) :
    ffDRPReverseRounds p g f n (W p g f x n) = x := by
    have hiso (m : TreeN) (u v : H p) : B p (W p g f u m) (W p g f v m) = B p u v := by
        induction m with
        | nil => rfl
        | cons k m ih =>
            cases k
            change B p (ffDRPProtectedRound p g f (W p g f u m))
                (ffDRPProtectedRound p g f (W p g f v m)) = B p u v
            rw [ff_drp_protected_round_isometry p g h,ih]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← ff_drp_protected_rounds_native_adjoint p g f n w, hiso]

def ffDRPPulledRecord (p : N) (g : FFLateralSite) (f n : TreeN) (lane : Bool) (x : H p) : H p :=
    ffDRPReverseRounds p g f (ord+n) (P p (ffDRPRegisterCut g lane) (W p g f x (ord+n)))

theorem ff_drp_pulled_record_pair (p : N) (g : FFLateralSite) (f n : TreeN) (c : Bool)
    (x y : H p) :
    B p x (ffDRPPulledRecord p g f n c y) =
      B p (P p (ffDRPRegisterCut g c) (W p g f x (ord+n)))
          (P p (ffDRPRegisterCut g c) (W p g f y (ord+n))) := by
    unfold ffDRPPulledRecord
    rw [← ff_drp_protected_rounds_native_adjoint,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]

theorem ff_drp_pulled_record_observed_energy (p : N) (g : FFLateralSite) (f n : TreeN)
    (c : Bool) (x : H p) :
    B p x (ffDRPPulledRecord p g f n c x) =
        E p (P p (ffDRPRegisterCut g c) (W p g f x (ord+n))) := by
    rw [ff_drp_pulled_record_pair,omegaHaarCompletion_pair_self]

theorem ff_drp_register_projection_calibrated_source (p : N) (g : FFLateralSite)
    (h : g.arity = o) (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n : TreeN) :
    let y := W p g f (X p g f a b) (ord+n)
    P p (ffDRPRegisterCut g false) y = W p g f (X p g f a 𝟘) (ord+n) ∧
    P p (ffDRPRegisterCut g true) y = W p g f (X p g f 𝟘 b) (ord+n) := by
    dsimp only
    constructor
    · rw [ff_drp_source_calibrated_vectors p g h f hf a b n,
          ff_drp_source_calibrated_vectors p g h f hf a 𝟘 n,
          omegaHaarCompletion_reminimize_add,
          (ff_drp_fixed_register_reads p g _ _ _).1,(ff_drp_fixed_register_reads p g _ _ _).1]
      simp only [ffDRPStored,mul_zero,neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    · rw [ff_drp_source_calibrated_vectors p g h f hf a b n,
          ff_drp_source_calibrated_vectors p g h f hf 𝟘 b n,
          omegaHaarCompletion_reminimize_add,
          (ff_drp_fixed_register_reads p g _ _ _).2,(ff_drp_fixed_register_reads p g _ _ _).2]
      simp only [ffDRPStored,mul_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_pullback_recovers_source_axes (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n : TreeN) :
    ffDRPPulledRecord p g f n false (X p g f a b) = X p g f a 𝟘 ∧
    ffDRPPulledRecord p g f n true (X p g f a b) = X p g f 𝟘 b := by
    obtain ⟨hl,hr⟩ := ff_drp_register_projection_calibrated_source p g h f hf a b n
    constructor
    · unfold ffDRPPulledRecord
      rw [hl, ff_drp_reverse_protected_rounds_left_inverse p g h]
    · unfold ffDRPPulledRecord
      rw [hr, ff_drp_reverse_protected_rounds_left_inverse p g h]

theorem ff_drp_pulled_axes_initially_both_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n : TreeN) (i j : Bool) :
    P p (ffDRPRegisterCut g i) (ffDRPPulledRecord p g f n j (X p g f a b)) = Z p := by
    obtain ⟨hl,hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    cases j with
    | false =>
        rw [hl]
        exact ff_drp_source_initial_register_dark p g h f a 𝟘 i
    | true =>
        rw [hr]
        exact ff_drp_source_initial_register_dark p g h f 𝟘 b i

theorem ff_drp_pulled_axes_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n : TreeN) :
    E p (ffDRPPulledRecord p g f n false (X p g f a b)) = ffDRPRecordGain g f*(a*a) ∧
    E p (ffDRPPulledRecord p g f n true (X p g f a b)) = ffDRPRecordGain g f*(b*b) := by
    obtain ⟨hl,hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    rw [hl,hr,ff_drp_calibrated_source_energy p g h f hf,ff_drp_calibrated_source_energy p g h f hf]
    simp only [mul_zero,add_zero,zero_add]
    exact ⟨True.intro,True.intro⟩

theorem ff_drp_pulled_axes_complete (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n m : TreeN) :
    A p (ffDRPPulledRecord p g f n false (X p g f a b))
        (ffDRPPulledRecord p g f m true (X p g f a b)) = X p g f a b := by
    obtain ⟨hl, _⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    obtain ⟨_, hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b m
    rw [hl,hr,ff_drp_source_span p g h f hf a 𝟘,ff_drp_source_span p g h f hf 𝟘 b,
        ff_drp_source_span p g h f hf a b,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_pulled_axes_orthogonal (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n m : TreeN) :
    B p (ffDRPPulledRecord p g f n false (X p g f a b))
        (ffDRPPulledRecord p g f m true (X p g f a b)) = 𝟘 := by
    obtain ⟨hl, _⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b n
    obtain ⟨_, hr⟩ := ff_drp_pullback_recovers_source_axes p g h f hf a b m
    rw [hl,hr,ff_drp_source_span p g h f hf a 𝟘,ff_drp_source_span p g h f hf 𝟘 b,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ff_drp_source_basis_orthogonal p g h f hf,mul_zero,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_record_advance_native_adjoint
#print axioms LocalStar.Rootless.ff_drp_writer_native_adjoint
#print axioms LocalStar.Rootless.ff_drp_protected_round_native_adjoint
#print axioms LocalStar.Rootless.ff_drp_protected_rounds_native_adjoint
#print axioms LocalStar.Rootless.ff_drp_reverse_protected_rounds_left_inverse
#print axioms LocalStar.Rootless.ff_drp_pulled_record_pair
#print axioms LocalStar.Rootless.ff_drp_pulled_record_observed_energy
#print axioms LocalStar.Rootless.ff_drp_register_projection_calibrated_source
#print axioms LocalStar.Rootless.ff_drp_pullback_recovers_source_axes
#print axioms LocalStar.Rootless.ff_drp_pulled_axes_initially_both_dark
#print axioms LocalStar.Rootless.ff_drp_pulled_axes_energy
#print axioms LocalStar.Rootless.ff_drp_pulled_axes_complete
#print axioms LocalStar.Rootless.ff_drp_pulled_axes_orthogonal
