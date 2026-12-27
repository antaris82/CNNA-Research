import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterTransfer
open Energy

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "i4" => s i3
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "M" => ffRecordMixedStep
local notation "V" => ffDRPRegisterMode
local notation "Y" => ffDRPRegisterInMode
local notation "K" => ffDRPRegisterPacket
local notation "C" => ffDRPRegisterCut
local notation "F" => ffDRPRecordAdvance
local notation "U" => ffDRPProtectedRound

theorem lateral_split (p : N) (g : FFLateralSite) (x : H p) :
    P p (ffComplexCut g) (L p g false x) =
      A p (L p g false (P p (ffComplexCut g) x))
        (S p (B p (ffLateralIn p g o) x) (ffLateralOut p g o)) := by
    let a := ffComplexCut g
    have e : A p (P p a x) (D p x (P p a x)) = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            ← add_assoc,add_comm (B p z (P p a x)) (B p z x),add_assoc,add_neg_cancel,add_zero]
    have h := ff_lateral_limit_outgoing p g (P p a x) (omegaHaarCompletion_reminimize_idem p a x)
    calc
        _ = P p a (L p g false (A p (P p a x) (D p x (P p a x)))) := by rw [e]
        _ = _ := by
            rw [ff_lateral_limit_add,omegaHaarCompletion_reminimize_add,h,ff_complex_cut_rank_one]

theorem mixed_fixes_read (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) :
    P p (C g b) (M p g f x) = P p (C g b) x := by
    have hp (y : H p) :
        M p g f (P p (C g b) y) = P p (C g b) y :=
        ff_drp_original_step_fixes_register_sector p g h f b _ (omegaHaarCompletion_reminimize_idem p _ _)
    have iso (x y : H p) : B p (M p g f x) (M p g f y) = B p x y := by
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint,
      ← hp z,iso,hp z]

theorem mixed_fixes_in (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (k : TreeN) :
    M p g f (Y p g b k) = Y p g b k := by
    let r := ffDRPRegisterSite g
    cases b
    · have hc : TreeN.PathLE i2 r.first.inlet.idx := by
        change TreeN.PathLE i2 i3
        decide
      have hf : P p (ffBufferRead g.node i4 r.first.inlet) (ffLateralIn p r.first k) = ffLateralIn p r.first k :=
        ff_buffer_read_same p g.node i4 r.first.inlet k
      exact ff_drp_original_step_fixes_register_arm p g h f r.first.inlet hc _ hf
    · have hc : TreeN.PathLE i2 r.secondIn.idx := by
        change TreeN.PathLE i2 (s i4)
        decide
      have hf : P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second k) = ffLateralIn p r.second k :=
        ff_buffer_read_same p g.node i4 r.secondIn k
      exact ff_drp_original_step_fixes_register_arm p g h f r.secondIn hc _ hf

theorem advance_cut (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) :
    P p (C g b) (F p g f x) =
        A p (F p g f (P p (C g b) x)) (S p (B p (Y p g b o) x) (V p g b o)) := by
    let r := ffDRPRegisterSite g
    have orig : M p g f (P p (C g b) x) = P p (C g b) x :=
        ff_drp_original_step_fixes_register_sector p g h f b _ (omegaHaarCompletion_reminimize_idem p _ _)
    have iso (x y : H p) : B p (M p g f x) (M p g f y) = B p x y := by
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
    have inlet : B p (Y p g b o) (M p g f x) = B p (Y p g b o) x := by
        calc
            _ = B p (M p g f (Y p g b o)) (M p g f x) := by rw [mixed_fixes_in p g h]
            _ = _ := iso _ _
    cases b
    · change M p g f (P p (ffComplexCut r.first) x) = P p (ffComplexCut r.first) x at orig
      have hp := mixed_fixes_read p g h f false x
      change P p (ffComplexCut r.first) (M p g f x) = P p (ffComplexCut r.first) x at hp
      change B p (ffLateralIn p r.first o) (M p g f x) = B p (ffLateralIn p r.first o) x at inlet
      change P p (ffComplexCut r.first) (L p r.second false (L p r.first false (M p g f x))) =
          A p (L p r.second false (L p r.first false (M p g f (P p (ffComplexCut r.first) x))))
            (S p (B p (ffLateralIn p r.first o) x) (ffLateralOut p r.first o))
      have ho := ff_lateral_other_cut_unchanged p r.second false r.first.out r.outOut r.outIn
        (L p r.first false (M p g f x))
      change P p (ffComplexCut r.first) (L p r.second false (L p r.first false (M p g f x))) =
        P p (ffComplexCut r.first) (L p r.first false (M p g f x)) at ho
      rw [ho,lateral_split,hp,inlet,orig]
      have hfix := ff_lateral_limit_outgoing p r.first (P p (ffComplexCut r.first) x)
        (omegaHaarCompletion_reminimize_idem p _ _)
      have e := ff_lateral_other_cut_fixed p r.second false r.first.out r.outOut r.outIn
        (L p r.first false (P p (ffComplexCut r.first) x))
      change L p r.second false (P p (ffComplexCut r.first) (L p r.first false (P p (ffComplexCut r.first) x))) =
          P p (ffComplexCut r.first) (L p r.first false (P p (ffComplexCut r.first) x)) at e
      rw [hfix] at e
      rw [e]
    · change M p g f (P p (ffComplexCut r.second) x) = P p (ffComplexCut r.second) x at orig
      have hp := mixed_fixes_read p g h f true x
      change P p (ffComplexCut r.second) (M p g f x) = P p (ffComplexCut r.second) x at hp
      change B p (ffLateralIn p r.second o) (M p g f x) = B p (ffLateralIn p r.second o) x at inlet
      have hf : P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second o) = ffLateralIn p r.second o :=
        ff_buffer_read_same p g.node i4 r.secondIn o
      have hy : L p r.first false (ffLateralIn p r.second o) = ffLateralIn p r.second o := by
        rw [← hf]
        exact ff_lateral_other_cut_fixed p r.first false r.secondIn (Ne.symm r.outIn) (Ne.symm r.inIn) _
      have e : B p (ffLateralIn p r.second o) (L p r.first false (M p g f x)) =
          B p (ffLateralIn p r.second o) x := by
        rw [← hy,ff_lateral_limit_pair,inlet,hy]
      change P p (ffComplexCut r.second) (L p r.second false (L p r.first false (M p g f x))) =
          A p (L p r.second false (L p r.first false (M p g f (P p (ffComplexCut r.second) x))))
            (S p (B p (ffLateralIn p r.second o) x) (ffLateralOut p r.second o))
      have ho := ff_lateral_other_cut_unchanged p r.first false r.secondOut (Ne.symm r.outOut) (Ne.symm r.inOut)
        (M p g f x)
      change P p (ffComplexCut r.second) (L p r.first false (M p g f x)) =
        P p (ffComplexCut r.second) (M p g f x) at ho
      rw [lateral_split,ho,hp,e,orig]
      have hh := ff_lateral_other_cut_fixed p r.first false r.secondOut (Ne.symm r.outOut) (Ne.symm r.inOut) x
      change L p r.first false (P p (ffComplexCut r.second) x) = P p (ffComplexCut r.second) x at hh
      rw [hh]

theorem advance_mode (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (k : TreeN) :
    F p g f (V p g b k) = V p g b (s k) := by
    unfold ffDRPRecordAdvance
    rw [ff_drp_original_step_fixes_register_mode p g h]
    cases b
    · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.1
    · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.2

theorem advance_in (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) :
    F p g f (Y p g b o) = V p g b o ∧
    F p g f (Y p g b i1) = Y p g b o := by
    let r := ffDRPRegisterSite g
    constructor <;> unfold ffDRPRecordAdvance <;> rw [mixed_fixes_in p g h]
    · cases b
      · exact (ff_paired_step_synchronous p r o).1
      · exact (ff_paired_step_synchronous p r o).2.1
    · cases b
      · have ho := ff_lateral_other_cut_fixed p r.second false r.first.inlet r.inOut r.inIn
            (ffLateralIn p r.first o)
        change L p r.second false (P p (ffBufferRead g.node i4 r.first.inlet) (ffLateralIn p r.first o)) =
            P p (ffBufferRead g.node i4 r.first.inlet) (ffLateralIn p r.first o) at ho
        rw [show P p (ffBufferRead g.node i4 r.first.inlet) (ffLateralIn p r.first o) = ffLateralIn p r.first o from
            ff_buffer_read_same p g.node i4 r.first.inlet o] at ho
        change L p r.second false (L p r.first false (ffLateralIn p r.first i1)) = ffLateralIn p r.first o
        rw [(ff_lateral_limit_arrows p r.first o).2.2.1]
        exact ho
      · have ho := ff_lateral_other_cut_fixed p r.first false r.secondIn (Ne.symm r.outIn) (Ne.symm r.inIn)
            (ffLateralIn p r.second i1)
        change L p r.first false (P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second i1)) =
            P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second i1) at ho
        rw [show P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second i1) = ffLateralIn p r.second i1 from
            ff_buffer_read_same p g.node i4 r.secondIn i1] at ho
        change L p r.second false (L p r.first false (ffLateralIn p r.second i1)) = ffLateralIn p r.second o
        rw [ho]
        exact (ff_lateral_limit_arrows p r.second o).2.2.1

theorem advance_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    F p g f (A p x y) = A p (F p g f x) (F p g f y) := by
    unfold ffDRPRecordAdvance ffPairedLateralStep ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) (A p x y) =
        A p (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) x)
          (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) y) from
        r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add,ff_lateral_limit_add,ff_lateral_limit_add]

theorem advance_scale (p : N) (g : FFLateralSite) (f : TreeN) (a : R) (x : H p) :
    F p g f (S p a x) = S p a (F p g f x) := by
    unfold ffDRPRecordAdvance ffPairedLateralStep ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) (S p a x) =
        S p a (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) x) from
        r247_iter_scale p _ _ TreeN.one x a,ff_lateral_limit_scale,ff_lateral_limit_scale,ff_lateral_limit_scale]

theorem advance_twice_cut (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) :
    P p (C g b) (F p g f (F p g f x)) =
        A p (A p (F p g f (F p g f (P p (C g b) x)))
             (S p (B p (Y p g b o) x) (V p g b i1)))
             (S p (B p (Y p g b i1) x) (V p g b o)) := by
    rw [advance_cut p g h,advance_cut p g h,advance_add,advance_scale,advance_mode p g h,
        ← (advance_in p g h f b).2,ff_drp_record_advance_isometry]

end LocalStar.Rootless.RegisterTransfer
