import Phase3_0265.SingleWorld
import Phase3_0265.SlowTrigger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ContactTreeN (turn turn_zero turn_one)
open CNNA.LoadedContact
open CNNA.InfiniteBlocks (offset mono offset_succ grows)
open CNNA.SlowTrigger (strip strip_add path_start)

namespace CNNA.Sparse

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
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def seek (t : TreeN) : TreeN → TreeN
    | [] => o
    | _ :: m => if t <ₚ offset m then seek t m else m

theorem located (i j m : TreeN) (hj : j <ₚ twoPow i) (hi : i <ₚ m) :
    seek (offset i + j) m = i := by
    induction m with
    | nil => exact (TreeN.not_lt_zero _ hi).elim
    | cons h n ih =>
        cases h
        rw [seek]
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hi) with ha|ha
        · subst n
          rw [ite_eq_right (fun hl => TreeN.not_lt_of_le (TreeN.le_add (offset i) j) hl)]
        · have hz := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset i) hj)
              (mono (TreeN.succ_le_of_lt ha))
          rw [ite_eq_left hz,ih ha]

def band (j : TreeN) := seek j (s j)

theorem index (i j : TreeN) (hj : j <ₚ twoPow i) : band (offset i+j) = i :=
    located i j _ hj (TreeN.lt_succ_of_le (TreeN.le_trans (grows i) (TreeN.le_add _ _)))

def value (t : TreeN) : QStar :=
    let a := band t
    let k := band a
    let j := strip (offset a) t
    let i := strip (offset k) a
    eps (k+a) * inv (SmallTurns.divisor (k+a) (i*twoPow a+j))

def signal (t : TreeN) : F := ofQ (value t)

theorem budget (a j : TreeN) (hj : j <ₚ twoPow a) :
    signal (offset a+j) * signal (offset a+j) ≤ ofQ (eps (K := QStar) a * eps a) := by
    have hu : signal (offset a+j) =
        SmallTurns.step (band a+a) (strip (offset (band a)) a * twoPow a+j) := by
        dsimp only [signal,value]
        rw [index a j hj,strip_add]
        rfl
    rw [hu]
    have hl : a ≤ₚ band a + a := by rw [TreeN.add_comm]; exact TreeN.le_add _ _
    exact TreeR.le_trans (SmallTurns.cost _ _)
        (ofQ_le_ofQ (TOField.mul_le_mul (eps_nonneg _) (eps_le_eps hl)
            (eps_nonneg _) (eps_le_eps hl)))

theorem chosen (k i j : TreeN) (hi : i <ₚ twoPow k) (hj : j <ₚ twoPow (offset k+i)) :
    signal (offset (offset k+i)+j) =
        SmallTurns.step (k+(offset k+i)) (i*twoPow (offset k+i)+j) := by
    dsimp only [signal,value]
    rw [index (offset k+i) j hj,index k i hi,strip_add,strip_add]
    rfl

variable (p : N) (c : Site) (b : TreeN) (x : V p)
local notation "W" => ffLateralIn p c.g.second
local notation "O" => orbit p c b
local notation "M₀" => meter p c
local notation "Z" => (fun t => M₀ (O x (s t)))

def reads : Prop := ∀ k i j, i <ₚ twoPow k → j <ₚ twoPow (offset k+i) →
    B p (W (offset (offset k+i)+j)) x =
        SmallTurns.step (k+(offset k+i)) (i*twoPow (offset k+i)+j)

variable (hx : reads p c x) (hp : pilot p c x = 𝟙)
include hx hp

theorem stretch (k i : TreeN) (hi : i <ₚ twoPow k) (j : TreeN) (hj : j ≤ₚ twoPow (offset k+i))
    (hz : Z (offset (offset k+i)) =
        M (turn (SmallTurns.path k i)) (Z (offset (offset k)))) :
    Z (offset (offset k+i)+j) =
        M (turn (SmallTurns.path (k+(offset k+i)) (i*twoPow (offset k+i)+j)))
            (Z (offset (offset k))) := by
    induction j with
    | nil =>
        dsimp only
        rw [show ([] : TreeN) = o from rfl,TreeN.add_zero,TreeN.add_zero,path_start]
        exact hz
    | cons a j ih =>
        cases a
        have hl := TreeN.lt_of_succ_le hj
        have hf : feed p c x (s (offset (offset k+i)+j)) = _ := hx k i j hi hl
        dsimp only at ih ⊢
        rw [show UnitChild.only :: j = s j from rfl,TreeN.add_succ,TreeN.add_succ,
            history,hp,one_mul,hf,ih (TreeN.le_of_lt hl),← r173Rotation_mul_assoc,SmallTurns.advance]

theorem portion (k i : TreeN) (hi : i ≤ₚ twoPow k) :
    Z (offset (offset k+i)) = M (turn (SmallTurns.path k i)) (Z (offset (offset k))) := by
    induction i with
    | nil =>
        dsimp only
        rw [show ([] : TreeN) = o from rfl,TreeN.add_zero,SmallTurns.path_zero,turn_zero,
            r173Rotation_mul_comm,r173Rotation_mul_one]
    | cons a i ih =>
        cases a
        have hl := TreeN.lt_of_succ_le hi
        have hh := stretch p c b x hx hp k i hl _ (TreeN.le_refl _) (ih (TreeN.le_of_lt hl))
        rw [TreeN.add_comm (i * twoPow (offset k+i)),← TreeN.succ_mul,path_start] at hh
        dsimp only
        rw [show UnitChild.only :: i = s i from rfl,TreeN.add_succ]
        exact hh

def time (k : TreeN) := s (offset (offset k))

theorem cycle (k : TreeN) :
    M₀ (O x (time (s k))) = (- (M₀ (O x (time k))).2, (M₀ (O x (time k))).1) := by
    have hh := portion p c b x hx hp k _ (TreeN.le_refl _)
    rw [SmallTurns.path_end,turn_one] at hh
    refine hh.trans ?_
    unfold r173RotationMul OmegaCellTreeN.quarter
    rw [zero_mul,one_mul,one_mul,zero_mul,zero_add,add_zero]
    rfl

theorem alternating (r : F) (hr : M₀ (O x (s o)) = (r,𝟘)) (k : TreeN) :
    outlet p c (O x (time (k+k))) = 𝟘 ∧ outlet p c (O x (time (s (k+k)))) = r*r := by
    have ha (i : TreeN) :
            (M₀ (O x (time (i+i)))).1 * (M₀ (O x (time (i+i)))).1 = r*r ∧
            (M₀ (O x (time (i+i)))).2 = 𝟘 := by
        induction i with
        | nil =>
            change (M₀ (O x (s o))).1 * (M₀ (O x (s o))).1 = r*r ∧ (M₀ (O x (s o))).2 = 𝟘
            rw [hr]
            exact ⟨rfl,rfl⟩
        | cons a i ih =>
            cases a
            have he : s i + s i = s (s (i+i)) := by rw [TreeN.succ_add,TreeN.add_succ]
            rw [show UnitChild.only :: i = s i from rfl,he,cycle p c b x hx hp,cycle p c b x hx hp]
            exact ⟨(neg_mul_neg _ _).trans ih.1,by rw [ih.2,neg_zero]⟩
    rw [outlet,outlet,cycle p c b x hx hp]
    exact ⟨by rw [(ha k).2,zero_mul],(ha k).1⟩

end CNNA.Sparse
