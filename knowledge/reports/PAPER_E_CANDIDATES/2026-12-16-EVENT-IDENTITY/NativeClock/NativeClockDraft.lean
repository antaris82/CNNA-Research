import Phase3_0172.GenesisBilateralBuffer
import Phase3_0206.GenesisDRPResidualCoupling

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeClockDraft

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

def mode (p v : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) : H p :=
  ffBufferMode p v b (ffBufferWord b c k)

def tick (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) : H p → H p :=
  r181ResponseEval p (ffBufferCycle p v b (ffBufferWord b c) l)

theorem tick_advance (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (hk : TreeN.PathLT k l) :
    tick p v b c l (mode p v b c k) = mode p v b c (s k) := by
  unfold tick mode
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_advance p _ (ff_buffer_arm_gram p v b c) l k hk

theorem tick_wrap (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) :
    tick p v b c l (mode p v b c l) = mode p v b c o := by
  unfold tick mode
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_top p _ (ff_buffer_arm_gram p v b c) l

theorem tick_pair (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) (x y : H p) :
    B p (tick p v b c l x) (tick p v b c l y) = B p x y := by
  unfold tick
  rw [ff_buffer_eval_cycle p v b _ l x (ff_buffer_arm_gram p v b c),
    ff_buffer_eval_cycle p v b _ l y (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_pair_preserved p _ (ff_buffer_arm_gram p v b c) l x y

theorem coefficient_advance (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (hk : TreeN.PathLT k l) (x : H p) :
    B p (mode p v b c (s k)) (tick p v b c l x) = B p (mode p v b c k) x := by
  rw [← tick_advance p v b c l k hk]
  exact tick_pair p v b c l _ x

theorem coefficient_wrap (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l : TreeN) (x : H p) :
    B p (mode p v b c o) (tick p v b c l x) = B p (mode p v b c l) x := by
  rw [← tick_wrap p v b c l]
  exact tick_pair p v b c l _ x

theorem mode_injective (p v : N) (b : TreeN) (c : Child (r248Arity b)) :
    Function.Injective (mode p v b c) := by
  intro i j he
  by_cases hn : i = j
  · exact hn
  · have h := (ff_buffer_arm_gram p v b c).2 i j hn
    change B p (mode p v b c i) (mode p v b c j) = 𝟘 at h
    rw [← he] at h
    have hh := (ff_buffer_arm_gram p v b c).1 i
    change B p (mode p v b c i) (mode p v b c i) = 𝟙 at hh
    exact False.elim (TreeR.zero_ne_one (h.symm.trans hh))

theorem mode_energy_equal (p v : N) (b : TreeN) (c : Child (r248Arity b)) (i j : TreeN) :
    omegaHaarCompletion_energy p (mode p v b c i) =
      omegaHaarCompletion_energy p (mode p v b c j) := by
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
  exact ((ff_buffer_arm_gram p v b c).1 i).trans ((ff_buffer_arm_gram p v b c).1 j).symm

theorem other_arm_fixed (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l k : TreeN) :
    tick p v b c l (mode p v b d k) = mode p v b d k := by
  unfold tick
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_external p _ l _ (fun n => ff_buffer_arms_orthogonal p v b c d hc n k)

theorem clock_arm_read (p v : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    omegaHaarCompletion_reminimize p (ffBufferRead v b c) (mode p v b c k) = mode p v b c k :=
  ff_buffer_read_same p v b c k

def mixedClock (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a d : F) : H p :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p a (mode p v b c o))
    (omegaHaarCompletion_scale p d (mode p v b c (s o)))

theorem mixed_coefficients (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a d : F) :
    B p (mode p v b c o) (mixedClock p v b c a d) = a ∧
    B p (mode p v b c (s o)) (mixedClock p v b c a d) = d := by
  have h := ff_buffer_arm_gram p v b c
  have hn : o ≠ s o := fun h => nomatch h
  have h01 : B p (mode p v b c o) (mode p v b c (s o)) = 𝟘 := h.2 o (s o) hn
  have h10 : B p (mode p v b c (s o)) (mode p v b c o) = 𝟘 := h.2 (s o) o hn.symm
  have h00 : B p (mode p v b c o) (mode p v b c o) = 𝟙 := h.1 o
  have h11 : B p (mode p v b c (s o)) (mode p v b c (s o)) = 𝟙 := h.1 (s o)
  unfold mixedClock
  constructor
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,h00,h01,mul_one,mul_zero,add_zero]
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,h10,h11,mul_zero,mul_one,zero_add]

theorem tick_mixed_swap (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a d : F) :
    tick p v b c (s o) (mixedClock p v b c a d) = mixedClock p v b c d a := by
  unfold mixedClock tick
  rw [r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale]
  change omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p a (tick p v b c (s o) (mode p v b c o)))
    (omegaHaarCompletion_scale p d (tick p v b c (s o) (mode p v b c (s o)))) = _
  rw [tick_advance p v b c (s o) o (TreeN.zero_lt_succ o),tick_wrap,
    omegaHaarCompletion_add_comm]

theorem balanced_clock_fixed (p v : N) (b : TreeN) (c : Child (r248Arity b)) (a : F) :
    tick p v b c (s o) (mixedClock p v b c a a) = mixedClock p v b c a a :=
  tick_mixed_swap p v b c a a

theorem no_energy_phase_decoder (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (decode : F → TreeN) (i j : TreeN) (hn : i ≠ j)
    (hi : decode (omegaHaarCompletion_energy p (mode p v b c i)) = i)
    (hj : decode (omegaHaarCompletion_energy p (mode p v b c j)) = j) : False :=
  hn (hi.symm.trans ((congrArg decode (mode_energy_equal p v b c i j)).trans hj))

theorem two_slot_no_decay (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (x : H p) (h0 : B p (mode p v b c o) x ≠ 𝟘)
    (h1 : B p (mode p v b c (s o)) x ≠ 𝟘) (n : TreeN) :
    let y := UnaryPath.iterate (tick p v b c (s o)) n x
    B p (mode p v b c o) y ≠ 𝟘 ∧ B p (mode p v b c (s o)) y ≠ 𝟘 := by
  induction n with
  | nil => exact ⟨h0,h1⟩
  | cons a n ih =>
    change B p (mode p v b c o) (tick p v b c (s o) (UnaryPath.iterate (tick p v b c (s o)) n x)) ≠ 𝟘 ∧
      B p (mode p v b c (s o)) (tick p v b c (s o) (UnaryPath.iterate (tick p v b c (s o)) n x)) ≠ 𝟘
    rw [coefficient_wrap, coefficient_advance p v b c (s o) o (TreeN.zero_lt_succ o)]
    exact ⟨ih.2,ih.1⟩

def mesh (l : TreeN) : Q := inv (cn (s l))
def phase (l k : TreeN) : Q := cn k * mesh l

theorem mesh_positive (l : TreeN) : 𝟘 < mesh l :=
  TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ l))

theorem phase_zero (l : TreeN) : phase l o = 𝟘 := by
  unfold phase
  change (𝟘 : Q) * mesh l = 𝟘
  rw [zero_mul]

theorem phase_full (l : TreeN) : phase l (s l) = 𝟙 :=
  TField.mul_inv_cancel' (TField.natCast_succ_ne_zero l)

theorem phase_nonneg (l k : TreeN) : 𝟘 ≤ phase l k :=
  TOField.mul_nonneg (TOField.natCast_nonneg k) (TOField.le_of_lt (mesh_positive l))

theorem phase_lt_one (l k : TreeN) (hk : TreeN.PathLT k (s l)) : phase l k < 𝟙 := by
  have hle : phase l k ≤ phase l (s l) :=
    TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (mesh_positive l))
      (TOField.le_of_lt (TOField.natCast_lt hk))
  have hn : phase l k ≠ phase l (s l) := by
    intro he
    unfold phase at he
    rw [mul_comm (cn k),mul_comm (cn (s l))] at he
    have he' := TField.mul_left_cancel' (fun h => (TOField.ne_of_lt (mesh_positive l)) h.symm) he
    exact TreeN.ne_of_lt hk (TOField.natCast_injective he')
  rw [← phase_full l]
  exact TOField.lt_of_le_of_ne hle hn

theorem phase_add (l k : TreeN) : phase l k + mesh l = phase l (s k) := by
  unfold phase
  change cn k * mesh l + mesh l = (𝟙 + cn k) * mesh l
  rw [right_distrib,one_mul,add_comm]

theorem drain_advance (l k : TreeN) (hk : TreeN.PathLT k l) :
    ffDRPUnitCount (phase l k + mesh l) = (o,phase l (s k)) := by
  rw [phase_add]
  apply ff_drp_unit_count_calibrate _ (phase_nonneg l (s k)) o _
    (phase_nonneg l (s k)) (phase_lt_one l (s k) (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only hk))
  change (𝟘 : Q) + phase l (s k) = phase l (s k)
  rw [zero_add]

theorem drain_wrap (l : TreeN) : ffDRPUnitCount (phase l l + mesh l) = (TreeN.one,phase l o) := by
  rw [phase_add,phase_full,phase_zero]
  apply ff_drp_unit_count_calibrate _ TOField.zero_le_one TreeN.one 𝟘
    (TOField.le_refl _) TOField.zero_lt_one
  rw [natCast_one,add_zero]

theorem clock_and_carry_advance (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (hk : TreeN.PathLT k l) :
    tick p v b c l (mode p v b c k) = mode p v b c (s k) ∧
    ffDRPUnitCount (phase l k + mesh l) = (o,phase l (s k)) :=
  ⟨tick_advance p v b c l k hk,drain_advance l k hk⟩

theorem clock_and_carry_wrap (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) :
    tick p v b c l (mode p v b c l) = mode p v b c o ∧
    ffDRPUnitCount (phase l l + mesh l) = (TreeN.one,phase l o) :=
  ⟨tick_wrap p v b c l,drain_wrap l⟩

theorem orbit_from_zero (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (hk : TreeN.PathLE k l) :
    UnaryPath.iterate (tick p v b c l) k (mode p v b c o) = mode p v b c k := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    cases a
    change TreeN.PathLE (s k) l at hk
    change tick p v b c l (UnaryPath.iterate (tick p v b c l) k (mode p v b c o)) = mode p v b c (s k)
    have hl := TreeN.lt_of_succ_le hk
    rw [ih (TreeN.le_of_lt hl),tick_advance p v b c l k hl]

theorem orbit_return (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) :
    UnaryPath.iterate (tick p v b c l) (s l) (mode p v b c o) = mode p v b c o := by
  change tick p v b c l (UnaryPath.iterate (tick p v b c l) l (mode p v b c o)) = mode p v b c o
  rw [orbit_from_zero p v b c l l (TreeN.le_refl l),tick_wrap]

theorem no_early_return (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (hk : TreeN.PathLE k l) (hn : k ≠ o) :
    UnaryPath.iterate (tick p v b c l) k (mode p v b c o) ≠ mode p v b c o := by
  rw [orbit_from_zero p v b c l k hk]
  exact fun h => hn (mode_injective p v b c h)

theorem recurrence_no_persistent_read {X : Type} (U : X → X) (x : X) (n : TreeN)
    (hreturn : UnaryPath.iterate U n x = x) (R : X → Bool) (hdark : R x = false) :
    R (UnaryPath.iterate U n x) = false := by
  rw [hreturn,hdark]

theorem no_accumulated_count_on_return {X : Type} (U : X → X) (x : X) (n : TreeN)
    (hreturn : UnaryPath.iterate U n x = x) (R : X → TreeN)
    (h0 : R x = o) (h1 : R (UnaryPath.iterate U n x) = TreeN.one) : False := by
  rw [hreturn,h0] at h1
  exact TreeN.succ_ne_zero o h1.symm

end LocalStar.Rootless.NativeClockDraft
