import Contact12Born
import Rot12Hold
import Sync12Ordinal
import SixArmBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

def select (x : H p) (a : F) :=
  A p (W p a (step m x)) (W p (𝟙 + -a) (ffPairedLateralStep p c.g x))

def responseAt (x : H p) := lamp p g (single (c:=c) g K x)
def advance (x : H p) := select m x (responseAt (c:=c) g K x)

theorem chosen (x : H p) (h : responseAt (c:=c) g K x = 𝟙) :
    advance m g K x = step m x := by
  rw [advance,h,select,add_neg_cancel,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem held (x : H p) (h : responseAt (c:=c) g K x = 𝟘) :
    advance m g K x = ffPairedLateralStep p c.g x := by
  rw [advance,h,select,neg_zero,add_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add]

def incoming (v : C) (b : Bool) : C := if b then (-v.1,-v.2) else (𝟘,𝟘)

theorem typed (x : H p) (v : C) (b : Bool) (hc : 𝟙 ≤ K*capacity v)
    (hx : inlet p c x o = incoming v b) :
    responseAt (c:=c) g K x = if b then 𝟙 else 𝟘 := by
  cases b
  · have hh : K*sense p c x ≤ 𝟘 := by
      rw [sense,hx]
      change K*(c109Half*(𝟘*𝟘+𝟘*𝟘)) ≤ 𝟘
      rw [zero_mul,zero_add,mul_zero,mul_zero]
      exact TreeR.le_refl _
    rw [responseAt,single,contact_ready p g K _ hh,lamp_ready]
    rfl
  · have hh : 𝟙 ≤ K*sense p c x := by
      rw [sense,hx]
      change 𝟙 ≤ K*(c109Half*((-v.1)*(-v.1)+(-v.2)*(-v.2)))
      rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
      exact hc
    rw [responseAt,single,contact_fire p g K _ hh,lamp_record]
    rfl

variable (q : C) (b : TreeN → Bool) (n : TreeN)

def seed := CNNA.SixArmBudget.preparePrefix p c (S m.charge q) (fun j => incoming q (b j)) n

def cycle := travel (advance m g K) (seed m q b n)

theorem next (k : TreeN) :
    cycle m g K q b n (s k) = advance m g K (cycle m g K q b n k) := rfl

theorem init_bank : bank p c (seed m q b n) = S m.charge q :=
  congrArg CNNA.JointStep.State.x (CNNA.SixArm.read_assign p c _ _)

theorem init_in {j : TreeN} (hj : lt j n) :
    inlet p c (seed m q b n) j = incoming q (b j) :=
  (congrFun (congrArg CNNA.JointStep.State.inlet
    (CNNA.SixArm.read_assign p c (S m.charge q)
      (CNNA.SixArmBudget.prefixAssign (fun i => incoming q (b i)) n))) j).trans
    (CNNA.SixArmBudget.assigned_prefix_lt _ n j hj)

def invariant (k : TreeN) :=
  bank p c (cycle m g K q b n k) = S m.charge (turn q (prior b k)) ∧
  ∀ j, lt (k+j) n → inlet p c (cycle m g K q b n k) j =
    incoming (turn q (prior b k)) (b (k+j))

theorem now {k : TreeN} (iv : invariant m g K q b n k) (hk : lt k n) :
    inlet p c (cycle m g K q b n k) o = incoming (turn q (prior b k)) (b k) := by
  have hh := iv.2 o (by rwa [TreeN.add_zero])
  rwa [TreeN.add_zero] at hh

theorem capacity_same (k : TreeN) : capacity (turn q k) = capacity q := by
  rw [capacity,turn_norm]; rfl

theorem inv (hc : 𝟙 ≤ K*capacity q) {k : TreeN} (hk : L k n) : invariant m g K q b n k := by
  induction k with
  | nil =>
    change bank p c (seed m q b n) = S m.charge (turn q o) ∧
      ∀ j, lt (o+j) n → inlet p c (seed m q b n) j = incoming (turn q o) (b (o+j))
    rw [turn_zero]
    refine ⟨init_bank m q b n,fun j => ?_⟩
    rw [TreeN.zero_add]
    exact init_in m q b n
  | cons z k ih =>
    cases z
    have hl := TreeN.lt_of_succ_le hk
    have iv := ih (TreeN.le_of_lt hl)
    have h := now m g K q b n iv hl
    have lamped := typed g K _ _ _ (by rwa [capacity_same]) h
    change invariant m g K q b n (s k)
    rw [invariant,next,prior_succ]
    cases he : b k
    · rw [he] at lamped
      rw [held m g K _ lamped,hold_bank]
      refine ⟨iv.1,fun j hl' => ?_⟩
      rw [TreeN.succ_add,← TreeN.add_succ] at hl' ⊢
      rw [hold_inlet]
      exact iv.2 _ hl'
    · rw [he] at lamped h
      rw [chosen m g K _ lamped]
      change bank p c _ = S m.charge (turn q (s (prior b k))) ∧ _
      rw [turn_succ]
      refine ⟨(CNNA.PaperESource.advance m _ _ iv.1 h).1,fun j hl' => ?_⟩
      rw [TreeN.succ_add,← TreeN.add_succ] at hl' ⊢
      rw [stream_step,iv.2 _ hl']
      change M O _ = incoming (turn q (s (prior b k))) _
      rw [turn_succ]
      cases b (k+s j)
      · simp only [incoming,Bool.false_eq_true,ite_false,r173RotationMul,mul_zero,neg_zero,add_zero]
      exact opposite _

end CNNA.PaperETrigger.Live
