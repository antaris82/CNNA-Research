import Phase3_0265.TrainMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ClockInlet (inlet)
open LocalStar.Rootless.ClockCharge (levelSum level_step occupation)
open CNNA.SixArm (Site)
open CNNA.WeakTrain (train start)
open CNNA.LoadedContact
open CNNA.InfiniteBlocks (offset offset_succ mono)
open CNNA.ContactTreeN (turn turn_zero turn_one)

namespace CNNA.SlowTrigger

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "C" => ffO6LadderCount
local notation "M" => r173RotationMul
local notation "q" => (natCast : TreeN → QStar)
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def strip : TreeN → TreeN → TreeN
    | [], j => j
    | _ :: m, j => strip m j.tail

theorem strip_add (m n : TreeN) : strip m (m+n) = n := by
    induction m with
    | nil => rfl
    | cons h j ih => exact ih

def pulseSteps (k : TreeN) : TreeN → TreeN → F
    | [], _ => 𝟘
    | _ :: i, j => if j <ₚ offset i then pulseSteps k i j
        else SmallTurns.step (k+i) (i*twoPow i + strip (offset i) j)

theorem read (k n i j : TreeN) (hi : i <ₚ n) (hj : j <ₚ twoPow i) :
    pulseSteps k n (offset i+j) = SmallTurns.step (k+i) (i*twoPow i+j) := by
    induction n with
    | nil => exact (TreeN.not_lt_zero _ hi).elim
    | cons h n ih =>
        cases h
        rw [pulseSteps]
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hi) with e|e
        · subst n
          rw [ite_eq_right (fun hl => TreeN.not_lt_of_le (TreeN.le_add (offset i) j) hl),strip_add]
        · have hz := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset i) hj)
              (mono (TreeN.succ_le_of_lt e))
          rw [ite_eq_left hz,ih e]

theorem width (i : TreeN) : s (offset i) = twoPow i := by
    induction i with
    | nil => rfl
    | cons h i ih =>
        cases h
        change s (offset (s i)) = twoPow (s i)
        rw [offset_succ,← TreeN.succ_add,ih,twoPow_succ]

theorem path_start (k i j : TreeN) :
    SmallTurns.path (k+i) (j * twoPow i) = SmallTurns.path k j := by
    unfold SmallTurns.path SmallTurns.point
    rw [natCast_mul,mul_assoc,natCast_twoPow_mul_eps_add]

variable (p : N) (c : Site) (b : TreeN) (r : F) (k n : TreeN)
local notation "f" => pulseSteps k n
local notation "y" => train p c o f (offset n)
local notation "x" => start p c r o f (offset n)
local notation "z" => (fun j => meter p c (orbit p c b x (s j)))
local notation "Q" => levelSum p (inlet c.g.second)
local notation "W" => ffLateralIn p c.g.second

theorem block (i : TreeN) (hi : i <ₚ n) (m : TreeN) (hm : m ≤ₚ twoPow i)
    (hz : z (offset i) = M (turn (SmallTurns.path k i)) (r,𝟘)) :
    z (offset i+m) = M (turn (SmallTurns.path (k+i) (i*twoPow i+m))) (r,𝟘) := by
    induction m with
    | nil =>
        change z (offset i+o) = M (turn (SmallTurns.path (k+i) (i*twoPow i+o))) (r,𝟘)
        rw [TreeN.add_zero,TreeN.add_zero,path_start]
        exact hz
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have ht := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset i) hj)
            (mono (TreeN.succ_le_of_lt hi))
        have hu : feed p c x (s (offset i+j)) = SmallTurns.step (k+i) (i*twoPow i+j) :=
            (WeakTrain.incoming p c o f r (offset n) (offset i+j)).trans
            ((WeakTrain.inside p c o f (offset n) _ ht).trans (read k n i j hi hj))
        change z (offset i+s j) = M (turn (SmallTurns.path (k+i) (i*twoPow i+s j))) (r,𝟘)
        dsimp only at ih ⊢
        rw [TreeN.add_succ,TreeN.add_succ,history,(WeakTrain.init p c o f r (offset n)).2.1,
            one_mul,hu,ih (TreeN.le_of_lt hj),← r173Rotation_mul_assoc,SmallTurns.advance]

theorem track (i : TreeN) (hi : i ≤ₚ n) :
    z (offset i) = M (turn (SmallTurns.path k i)) (r,𝟘) := by
    induction i with
    | nil =>
        change z o = M (turn (SmallTurns.path k o)) (r,𝟘)
        rw [SmallTurns.path_zero,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one]
        exact WeakTrain.waiting p c b o f r (offset n) (s o) (TreeN.le_refl _)
    | cons h i ih =>
        cases h
        have ht := TreeN.lt_of_succ_le hi
        have ha := block p c b r k n i ht (twoPow i) (TreeN.le_refl _) (ih (TreeN.le_of_lt ht))
        rw [TreeN.add_comm (i * twoPow i),← TreeN.succ_mul,path_start] at ha
        exact ha

def price (j : TreeN) := E p (train p c o f j) + Q j y

theorem increment (j : TreeN) (hj : j <ₚ offset n) :
    price p c k n (s j) = price p c k n j + C (s j) * (f j * f j) := by
    have hh : occupation p (inlet c.g.second) j y = f j * f j := by
        have hu : B p (W j) y = f j := WeakTrain.inside p c o f (offset n) j hj
        change B p (W j) y * B p (W j) y = _
        rw [hu]
    have hn : C (s j) = 𝟙 + C j := by
        change ofQ ((𝟙 : QStar) + natCast j) = _
        rw [ofQ_add,ofQ_one]
        rfl
    rw [price,price,level_step,hh,hn,right_distrib,one_mul,WeakTrain.price,
        add_comm (f j*f j),add_add_add_comm]

def cap (k i : TreeN) : F :=
    ofQ (q (twoPow (s i)) * (δ (k+i) * δ (k+i)))

theorem local_cost (i j : TreeN) (hi : i <ₚ n) (hj : j <ₚ twoPow i) :
    C (s (offset i+j)) * (f (offset i+j) * f (offset i+j)) ≤ cap k i := by
    have hu := TreeN.add_lt_add_left (offset i) hj
    have hn : s (offset i+j) ≤ₚ twoPow (s i) := by
        rw [← width,offset_succ]
        exact TreeN.le_trans (TreeN.succ_le_of_lt hu) (TreeN.le_succ _)
    have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (f (offset i+j)))
        (TreeR.ofQ_le_ofQ (natCast_le hn))
    rw [mul_comm,mul_comm _ (ofQ (q (twoPow (s i))))] at h
    apply TreeR.le_trans h
    rw [cap,ofQ_mul,read k n i j hi hj]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (natCast_nonneg _))
        (SmallTurns.cost (k+i) _)

theorem block_price (i : TreeN) (hi : i <ₚ n) (m : TreeN) (hm : m ≤ₚ twoPow i) :
    price p c k n (offset i+m) ≤ price p c k n (offset i) + C m * cap k i := by
    induction m with
    | nil =>
        change price p c k n (offset i+o) ≤ _ + ofQ (𝟘 : QStar) * cap k i
        rw [TreeN.add_zero,ofQ_zero,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have ht := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset i) hj)
            (mono (TreeN.succ_le_of_lt hi))
        change price p c k n (offset i+s j) ≤ _ + ofQ ((𝟙 : QStar) + natCast j) * cap k i
        rw [TreeN.add_succ,increment p c k n _ ht,ofQ_add,ofQ_one,right_distrib,
            one_mul,add_comm (cap k i),← add_assoc]
        exact TreeR.add_le_add (ih (TreeN.le_of_lt hj)) (local_cost k n i j hi hj)

theorem block_cap (k i : TreeN) :
    C (twoPow i) * cap k i = ofQ (δ k * δ k + δ k * δ k) := by
    rw [ffO6LadderCount,cap,← ofQ_mul,twoPow_succ,natCast_add,← mul_assoc,left_distrib,
        right_distrib,mul_mul_mul_comm (q (twoPow i)) (q (twoPow i)),
        natCast_twoPow_mul_eps_add]

theorem total_price (i : TreeN) (hi : i ≤ₚ n) :
    price p c k n (offset i) ≤ C i * ofQ (δ k * δ k + δ k * δ k) := by
    induction i with
    | nil =>
        change E p (omegaHaarCompletion_zero p) + Q o y ≤ ofQ (𝟘 : QStar) * _
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,
            levelSum,ClockCharge.clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right,
            zero_add,ofQ_zero,zero_mul]
        exact TreeR.le_refl _
    | cons h i ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hi
        have ha := block_price p c k n i hj (twoPow i) (TreeN.le_refl _)
        rw [block_cap] at ha
        change price p c k n (offset i+twoPow i) ≤ ofQ ((𝟙 : QStar) + natCast i) * _
        rw [ofQ_add,ofQ_one,right_distrib,one_mul,add_comm (ofQ (δ k * δ k + δ k * δ k))]
        exact TreeR.le_trans ha (TreeR.add_le_add_right _ (ih (TreeN.le_of_lt hj)))

theorem combined (h m : TreeN) :
    let a := train p c o (pulseSteps (s h) (twoPow (s h))) (offset (twoPow (s h)))
    E p a + Q m a ≤ ofQ (δ h) := by
    let l := twoPow (s h)
    let u := pulseSteps (s h) l
    let a := train p c o u (offset l)
    have hh := total_price p c (s h) l l (TreeN.le_refl _)
    have he : C l * ofQ (δ (s h)*δ (s h)+δ (s h)*δ (s h)) = ofQ (δ h) := by
        unfold l ffO6LadderCount
        rw [← ofQ_mul,left_distrib,← mul_assoc,natCast_twoPow_mul_eps,one_mul,eps_succ_add]
    rw [he] at hh
    change E p a + Q m a ≤ _
    have hl : Q m a ≤ Q (offset l) a := by
        rcases TreeN.le_or_lt m (offset l) with hl | hl
        · exact InfiniteMoment.monotone p c a hl
        · have hz : Q m a = Q (offset l) a := TrainMoment.settled p c o (offset l) u m
              (TreeN.le_of_lt hl)
          rw [hz]
          exact TreeR.le_refl _
    exact TreeR.le_trans (TreeR.add_le_add_left _ hl) hh

theorem weak_both (h : TreeN) :
    ∃ a : V p, (∀ m : TreeN, E p a + Q m a ≤ ofQ (δ h)) ∧
        let w := omegaHaarCompletion_add p (loaded p c r 𝟙) a
        E p w = (r*r+𝟙)+E p a ∧ meter p c w = (r,𝟘) ∧
        ∀ j, meter p c (orbit p c b w (twoPow (twoPow (s h))+j)) = (𝟘,r) := by
    let l := twoPow (s h)
    let u := pulseSteps (s h) l
    have hh := track p c b r (s h) (twoPow (s h)) (twoPow (s h)) (TreeN.le_refl _)
    dsimp only at hh
    rw [SmallTurns.path_end,turn_one] at hh
    refine ⟨train p c o u (offset l),combined p c h,WeakTrain.total p c o u r _,
        (WeakTrain.init p c o u r _).1,?_⟩
    intro j
    rw [← width (twoPow (s h))]
    refine (WeakTrain.steady p c b o u r (offset l) j).trans (hh.trans ?_)
    change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
    rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]

end CNNA.SlowTrigger
