import Phase3_0265.BlockLimit
import Phase3_0007.SquareSeries

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ContactTreeN (turn turn_zero turn_one)
open CNNA.LoadedContact
open CNNA.WeakTrain (train packet outside inside spare zero_slot)

namespace CNNA.InfiniteBlocks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
variable (p : N) (c : Site) (b : TreeN)
local notation "W" => ffLateralIn p c.g.second
local notation "L" => mode p c.g.first c.l
local notation "O" => orbit p c b
local notation "I" => ClosedReturn.slot p c.toPorts
local notation "R" => loaded p c
local notation "P" => blocks p c
local notation "M₀" => meter p c
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem finite_spare (j n : TreeN) : B p (L j) (P n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        rw [blocks,omegaHaarCompletion_pair_add_right,packet,spare,ih,zero_add]

theorem finite_slot (n : TreeN) : I (P n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        have he := zero_slot p c (offset n) (SmallTurns.step n) (twoPow n)
        unfold ClosedReturn.slot at ih he ⊢
        rw [blocks,omegaHaarCompletion_pair_add_right,packet,ih,he,zero_add]

theorem read_after (k j : TreeN) (hj : j <ₚ twoPow k) (n : TreeN) (hn : s k ≤ₚ n) :
    B p (W (offset k+j)) (P n) = SmallTurns.step k j := by
    induction n with
    | nil => exact (TreeN.not_lt_zero _ (TreeN.lt_of_succ_le hn)).elim
    | cons h n ih =>
        cases h
        have hl := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hn)
        rw [blocks,omegaHaarCompletion_pair_add_right,packet]
        rcases TreeN.eq_or_lt_of_le hl with e|e
        · subst n
          rw [later_mode p c _ _ (TreeN.le_add _ _),zero_add,inside p c _ _ _ _ hj]
        · have hb := mono (TreeN.succ_le_of_lt e)
          rw [offset_succ] at hb
          have ha := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset k) hj) hb
          rw [ih (TreeN.succ_le_of_lt e),outside p c _ _ _ _ (Or.inl ha),add_zero]

variable (y : V p) (hy : OmegaHaarCompletionConverges p (blocks p c) y)
include hy

theorem limit_read (k j : TreeN) (hj : j <ₚ twoPow k) :
    B p (W (offset k+j)) y = SmallTurns.step k j :=
    p3g_pair_eventually_constant p P y _ hy _ (s k) (read_after p c k j hj)

theorem limit_spare (j : TreeN) : B p (L j) y = 𝟘 :=
    p3g_pair_eventually_constant p P y _ hy _ o (fun n _ => finite_spare p c j n)

theorem limit_slot : I y = 𝟘 :=
    p3g_pair_eventually_constant p P y _ hy _ o (fun n _ => finite_slot p c n)

variable (r : F)
local notation "z" => A p (R r 𝟙) y

theorem limit_loaded : M₀ z = (r,𝟘) ∧ pilot p c z = 𝟙 ∧ feed p c z o = 𝟘 := by
    have h := initialized p c r 𝟙 𝟘 o
    rw [pulse_zero] at h
    have hz := limit_slot p c y hy
    change _ ∧ _ ∧ I z = _
    unfold meter pilot ClosedReturn.slot
    unfold ClosedReturn.slot at hz
    simp only [omegaHaarCompletion_pair_add_right,limit_spare p c y hy,hz,add_zero]
    exact h

theorem actual_feed (k j : TreeN) (hj : j <ₚ twoPow k) :
    feed p c z (s (offset k+j)) = SmallTurns.step k j := by
    change B p (W (offset k+j)) z = _
    simp only [loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        inlet_orth,mul_zero,zero_add,limit_read p c y hy k j hj]

def tick (k : TreeN) := s (offset k)

theorem path_read (k j : TreeN) (hj : j ≤ₚ twoPow k) :
    M₀ (O z (s (offset k+j))) = M (turn (SmallTurns.path k j)) (M₀ (O z (tick k))) := by
    induction j with
    | nil =>
        change M₀ (O z (s (offset k+o))) = M (turn (SmallTurns.path k o)) _
        rw [TreeN.add_zero,SmallTurns.path_zero,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one]
        rfl
    | cons a j ih =>
        cases a
        have hl := TreeN.lt_of_succ_le hj
        change M₀ (O z (s (offset k+s j))) = M (turn (SmallTurns.path k (s j))) _
        rw [TreeN.add_succ,history,(limit_loaded p c y hy r).2.1,one_mul,
            actual_feed p c y hy r k j hl,ih (TreeN.le_of_lt hl),← r173Rotation_mul_assoc,SmallTurns.advance]

theorem cycle (k : TreeN) :
    M₀ (O z (tick (s k))) = (- (M₀ (O z (tick k))).2, (M₀ (O z (tick k))).1) := by
    have hx := path_read p c b y hy r k (twoPow k) (TreeN.le_refl _)
    rw [SmallTurns.path_end,turn_one] at hx
    refine hx.trans ?_
    unfold r173RotationMul OmegaCellTreeN.quarter
    rw [zero_mul,one_mul,one_mul,zero_mul,zero_add,add_zero]

theorem alternating (k : TreeN) :
    outlet p c (O z (tick (k+k))) = 𝟘 ∧ outlet p c (O z (tick (s (k+k)))) = r*r := by
    have ha (i : TreeN) :
            (M₀ (O z (tick (i+i)))).1 * (M₀ (O z (tick (i+i)))).1 = r*r ∧
            (M₀ (O z (tick (i+i)))).2 = 𝟘 := by
        induction i with
        | nil =>
            have hh : M₀ (O z (s o)) = (r,𝟘) := (hold p c b z o
                (limit_loaded p c y hy r).2.2).trans (limit_loaded p c y hy r).1
            change (M₀ (O z (s o))).1 * (M₀ (O z (s o))).1 = r*r ∧ (M₀ (O z (s o))).2 = 𝟘
            rw [hh]
            exact ⟨rfl,rfl⟩
        | cons a i ih =>
            cases a
            have he : s i + s i = s (s (i+i)) := by rw [TreeN.succ_add,TreeN.add_succ]
            rw [show UnitChild.only :: i = s i from rfl,he,cycle p c b y hy r,cycle p c b y hy r]
            exact ⟨(neg_mul_neg _ _).trans ih.1,by rw [ih.2,neg_zero]⟩
    rw [outlet,outlet,cycle p c b y hy r]
    exact ⟨by rw [(ha k).2,zero_mul],(ha k).1⟩

end CNNA.InfiniteBlocks
