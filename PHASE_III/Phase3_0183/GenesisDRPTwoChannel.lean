import Phase3_0183.GenesisDRPStationaryPort
import Phase3_0176.GenesisPhaseStationarity

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "U" => ffLateralLimit
local notation "F" => ffPhaseOutput
local notation "C" => ffDRPBank

private theorem drpGram (p : N) (g : FFLateralSite) : ffCycleGram p (X p g) :=
    ff_buffer_arm_gram p g.node g.arity g.out

private theorem drpZ (p : N) (a : OmegaHaarAnchorIndex) : P p a (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_zero_right]

private theorem drpTailFixed (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffTailArm g.node g.arity g.out (s o)) (X p g (s j)) = X p g (s j) :=
    ff_record_tail_contains_age p g (s o) (s j) (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.zero_le j)))

theorem ff_drp_bank_fixed (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    P p (F g) (C p g j bs) = C p g j bs ∧
        P p (ffTailArm g.node g.arity g.out (s o)) (C p g j bs) = C p g j bs := by
    induction bs generalizing j with
    | nil => exact ⟨drpZ p _,drpZ p _⟩
    | cons b bs ih =>
        constructor
        · rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
              show P p (F g) (X p g (s j)) = X p g (s j) from
                  ff_buffer_read_same p g.node g.arity g.out (s j),(ih (s j)).1]
        · rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
              drpTailFixed p g j,(ih (s j)).2]

private theorem drpTailLE (g : FFLateralSite) :
    OmegaHaarAnchorLE (ffTailArm g.node g.arity g.out (s o)) (F g) := by
    refine ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image o _ _ _).mpr ⟨
        [Child.first (TreeN.zero_lt_succ (s g.arity))],rfl⟩⟩

theorem ff_drp_terminal_bank_extracted (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : TreeR QStar) (xs bs : List (TreeR QStar)) :
    P p (ffTailArm g.node g.arity g.out (s o))
        (ffDRPRun p g f (LocalStar.countL xs) (ffDRPState p g f a t xs bs)) =
      C p g o (ffDRPTerminal g f a t xs bs).2.2 := by
    rw [ff_drp_run_train p g f hf]
    dsimp only
    have hz : P p (ffTailArm g.node g.arity g.out (s o)) (ffRecordTransverse p g f) = Z p := by
        rw [← omegaHaarCompletion_reminimize_nested_down p _ _ (drpTailLE g),
            ff_record_foreign_transverse_dark p g f hf,drpZ]
    unfold ffDRPState
    simp only [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        ff_record_tail_before_age_dark p g (s o) o (TreeN.lt_succ_self o),hz,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_zero_add,(ff_drp_bank_fixed p g o _).2]

theorem ff_drp_two_channel_complete (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    𝟘 ≤ ffPersistentPhaseEffect p g false (C p g j bs) ∧
    𝟘 ≤ ffPersistentPhaseEffect p g true (C p g j bs) ∧
    ffPersistentPhaseEffect p g true (C p g j bs) + ffPersistentPhaseEffect p g false (C p g j bs) =
        E p (C p g j bs) := by
    refine ⟨ff_phase_effect_nonnegative p g false _,ff_phase_effect_nonnegative p g true _,?_⟩
    rw [ff_phase_effect_complete,(ff_drp_bank_fixed p g j bs).1]

private theorem drpBankEarlier (p : N) (g : FFLateralSite) (k j : TreeN)
    (h : TreeN.PathLT k (s j)) (bs : List (TreeR QStar)) :
    B p (X p g k) (C p g j bs) = 𝟘 := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons b bs ih =>
        have hn : k ≠ s j := fun he => TreeN.lt_irrefl _ (he ▸ h)
        have h' := TreeN.lt_of_lt_of_le h (TreeN.le_of_lt (TreeN.lt_succ_self (s j)))
        rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            (drpGram p g).2 k (s j) hn,ih (s j) h',mul_zero,add_zero]

private theorem drpBankHead (p : N) (g : FFLateralSite) (j : TreeN) (b : TreeR QStar)
    (bs : List (TreeR QStar)) : B p (X p g (s j)) (C p g j (b :: bs)) = b := by
    rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        (drpGram p g).1,drpBankEarlier p g _ _ (TreeN.lt_succ_self _),mul_one,add_zero]

def ffDRPSquareSum : List (TreeR QStar) → TreeR QStar
    | [] => 𝟘
    | b :: bs => b*b + ffDRPSquareSum bs

theorem ff_drp_bank_energy (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    E p (C p g j bs) = ffDRPSquareSum bs := by
    induction bs generalizing j with
    | nil => rw [ffDRPBank,ffDRPSquareSum,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    | cons b bs ih =>
        have he := drpBankEarlier p g (s j) (s j) (TreeN.lt_succ_self _) bs
        rw [ffDRPBank,ffDRPSquareSum,← omegaHaarCompletion_pair_self]
        simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
            (drpGram p g).1 (s j),he,mul_zero]
        rw [omegaHaarCompletion_pair_comm p (C p g (s j) bs) (X p g (s j)),he,zero_add,mul_one,add_zero,
            omegaHaarCompletion_pair_self,ih]

theorem ff_drp_bank_shift (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    U p g false (C p g j bs) = C p g (s j) bs := by
    induction bs generalizing j with
    | nil =>
        have he := ff_lateral_limit_scale p g false 𝟘 (Z p)
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at he
        exact he
    | cons b bs ih =>
        rw [ffDRPBank,ffDRPBank,ff_lateral_limit_add,ff_lateral_limit_scale,
            (ff_lateral_limit_arrows p g (s j)).2.1,ih]

def ffDRPLagSum : List (TreeR QStar) → TreeR QStar
    | [] => 𝟘
    | [_] => 𝟘
    | b :: d :: bs => d*b + ffDRPLagSum (d :: bs)

private theorem drpBankLag (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    B p (C p g j bs) (C p g (s j) bs) = ffDRPLagSum bs := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons b bs ih =>
        have h₁ := drpBankEarlier p g (s j) (s j) (TreeN.lt_succ_self _) (b :: bs)
        rw [show C p g j (b :: bs) = A p (S p b (X p g (s j))) (C p g (s j) bs) from rfl,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,h₁,mul_zero,zero_add,
            show C p g (s j) (b :: bs) = A p (S p b (X p g (s (s j)))) (C p g (s (s j)) bs) from rfl,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih (s j),
            omegaHaarCompletion_pair_comm p (C p g (s j) bs) (X p g (s (s j)))]
        cases bs with
        | nil =>
            rw [ffDRPBank,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add]
            rfl
        | cons d bs => rw [drpBankHead,mul_comm b d]; rfl

theorem ff_drp_bank_channel_sum (p : N) (g : FFLateralSite) (j : TreeN) (bs : List (TreeR QStar)) :
    ffPersistentPhaseEffect p g false (C p g j bs) =
        ofQ (eps (K := QStar) TreeN.one) * (ffDRPSquareSum bs + ffDRPLagSum bs) := by
    rw [ff_phase_effect_formula]
    unfold ffPersistentPhaseLag
    rw [(ff_drp_bank_fixed p g j bs).1,ff_drp_bank_energy,ff_drp_bank_shift,drpBankLag]

def ffDRPTerminalChannel (p : N) (g : FFLateralSite) (f : TreeN) (b : Bool)
    (a t : TreeR QStar) (xs : List (TreeR QStar)) : TreeR QStar :=
    ffPersistentPhaseEffect p g b
      (P p (ffTailArm g.node g.arity g.out (s o))
        (ffDRPRun p g f (LocalStar.countL xs) (ffDRPState p g f a t xs [])))

theorem ff_drp_run_two_positive_channels (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : TreeR QStar) (xs : List (TreeR QStar)) :
    let bs := (ffDRPTerminal g f a t xs []).2.2
    let u := ffDRPTerminalChannel p g f false a t xs
    let v := ffDRPTerminalChannel p g f true a t xs
    𝟘 ≤ u ∧ 𝟘 ≤ v ∧ v+u = ffDRPSquareSum bs ∧
        u = ofQ (eps (K := QStar) TreeN.one) * (ffDRPSquareSum bs + ffDRPLagSum bs) := by
    dsimp only
    unfold ffDRPTerminalChannel
    rw [ff_drp_terminal_bank_extracted p g f hf]
    obtain ⟨hl,hr,he⟩ := ff_drp_two_channel_complete p g o (ffDRPTerminal g f a t xs []).2.2
    rw [ff_drp_bank_energy] at he
    exact ⟨hl,hr,he,ff_drp_bank_channel_sum p g o _⟩

#print axioms LocalStar.Rootless.ff_drp_bank_fixed
#print axioms LocalStar.Rootless.ff_drp_terminal_bank_extracted
#print axioms LocalStar.Rootless.ff_drp_two_channel_complete
#print axioms LocalStar.Rootless.ff_drp_bank_energy
#print axioms LocalStar.Rootless.ff_drp_bank_shift
#print axioms LocalStar.Rootless.ff_drp_bank_channel_sum
#print axioms LocalStar.Rootless.ff_drp_run_two_positive_channels

end LocalStar.Rootless
