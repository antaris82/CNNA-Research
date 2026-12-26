import Phase3_0265.SlowTrigger
import Phase3_0265.SingleWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.ClockCharge
open CNNA.ClockInlet (inlet)
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (offset offset_succ grows mono)
open CNNA.SlowTrigger (cap width block_cap)

namespace CNNA.Sparse

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => ffO6LadderCount
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (y : V p)
local notation "g" => inlet c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => levelSum p g
local notation "R" => release p g

def joint (m : TreeN) := R y m + Q m y

theorem joint_step (m : TreeN) : joint p c y (s m) =
    joint p c y m + C (s m) * (B p (W m) y * B p (W m) y) := by
    have hn : C (s m) = 𝟙 + C m := by
        change ofQ ((𝟙 : QStar) + natCast m) = _
        rw [ofQ_add,ofQ_one]
        rfl
    rw [joint,joint,release_step,level_step,hn,right_distrib,one_mul,
        add_add_add_comm (R y m)]
    rfl

theorem joint_mono {l m : TreeN} (h : l ≤ₚ m) : joint p c y l ≤ joint p c y m := by
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction j with
    | nil =>
        change joint p c y l ≤ joint p c y (l+o)
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hn : 𝟘 ≤ C (s (l+j)) := TreeR.ofQ_le_ofQ (natCast_nonneg _)
        have hw := TreeR.mul_le_mul_of_nonneg_left hn (omegaReal_square_nonneg (B p (W (l+j)) y))
        rw [mul_zero] at hw
        change joint p c y l ≤ joint p c y (l+s j)
        rw [TreeN.add_succ,joint_step]
        have hb := TreeR.add_le_add ih hw
        rw [add_zero] at hb
        exact hb

def margin (k : TreeN) : F := ofQ (δ k + δ k)

variable (hy : ∀ k i j : TreeN, i <ₚ twoPow k → j <ₚ twoPow (offset k + i) →
    omegaHaarCompletion_pair p (ffLateralIn p c.g.second (offset (offset k+i) + j)) y =
        SmallTurns.step (k+(offset k+i)) (i*twoPow (offset k+i) + j))

include hy

local notation "J" => joint p c y

theorem one_cost (k i j : TreeN) (hi : i <ₚ twoPow k) (hj : j <ₚ twoPow (offset k+i)) :
    let a := offset k+i
    C (s (offset a+j)) * (B p (W (offset a+j)) y * B p (W (offset a+j)) y) ≤ cap k a := by
    dsimp only
    let a := offset k+i
    have hu := TreeN.add_lt_add_left (offset a) hj
    have hn : s (offset a+j) ≤ₚ twoPow (s a) := by
        rw [← width,offset_succ]
        exact TreeN.le_trans (TreeN.succ_le_of_lt hu) (TreeN.le_succ _)
    have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (B p (W (offset a+j)) y))
        (TreeR.ofQ_le_ofQ (natCast_le hn))
    rw [mul_comm,mul_comm _ (ofQ (natCast (K := QStar) (twoPow (s a))))] at h
    apply TreeR.le_trans h
    rw [cap,ofQ_mul,hy k i j hi hj]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (natCast_nonneg _))
        (SmallTurns.cost (k+a) _)

theorem slice_cost (k i m : TreeN) (hi : i <ₚ twoPow k) (hm : m ≤ₚ twoPow (offset k+i)) :
    let a := offset k+i
    J (offset a+m) ≤ J (offset a) + C m * cap k a := by
    dsimp only
    induction m with
    | nil =>
        change J (offset (offset k+i)+o) ≤ _ + ofQ (𝟘 : QStar) * cap k (offset k+i)
        rw [TreeN.add_zero,ofQ_zero,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        change J (offset (offset k+i)+s j) ≤ _ + ofQ ((𝟙 : QStar) + natCast j) * cap k (offset k+i)
        rw [TreeN.add_succ,joint_step,ofQ_add,ofQ_one,right_distrib,
            one_mul,add_comm (cap k (offset k+i)),← add_assoc]
        exact TreeR.add_le_add (ih (TreeN.le_of_lt hj)) (one_cost p c y hy k i j hi hj)

theorem group_cost (k i : TreeN) (hi : i ≤ₚ twoPow k) :
    J (offset (offset k+i)) ≤ J (offset (offset k)) + C i * ofQ (δ k * δ k + δ k * δ k) := by
    induction i with
    | nil =>
        change J (offset (offset k+o)) ≤ _ + ofQ (𝟘 : QStar) * _
        rw [TreeN.add_zero,ofQ_zero,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons h i ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hi
        have ha := slice_cost p c y hy k i (twoPow (offset k+i)) hj (TreeN.le_refl _)
        dsimp only at ha
        rw [block_cap] at ha
        change J (offset (offset k+s i)) ≤ _ + ofQ ((𝟙 : QStar) + natCast i) * _
        rw [TreeN.add_succ,offset_succ,ofQ_add,ofQ_one,right_distrib,one_mul,
            add_comm (ofQ (δ k * δ k + δ k * δ k)),← add_assoc]
        exact TreeR.le_trans ha (TreeR.add_le_add_right _ (ih (TreeN.le_of_lt hj)))

theorem group_bound (k : TreeN) :
    J (offset (offset (s k))) ≤ J (offset (offset k)) + margin k := by
    have h := group_cost p c y hy k (twoPow k) (TreeN.le_refl _)
    rw [ffO6LadderCount,← ofQ_mul,left_distrib,← mul_assoc,natCast_twoPow_mul_eps,one_mul] at h
    exact h

theorem total (k : TreeN) :
    J (offset (offset k)) + (margin k + margin k) ≤ margin o + margin o := by
    induction k with
    | nil =>
        change (𝟘 + Q o y) + (margin o + margin o) ≤ _
        rw [levelSum,clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right,
            zero_add,zero_add]
        exact TreeR.le_refl _
    | cons h k ih =>
        cases h
        have hm : margin (s k) + margin (s k) = margin k := by
            rw [margin,margin,eps_succ_add,← ofQ_add]
        change J (offset (offset (s k))) + (margin (s k) + margin (s k)) ≤ _
        rw [hm]
        have hx := TreeR.add_le_add_right (margin k) (group_bound p c y hy k)
        rw [add_assoc] at hx
        exact TreeR.le_trans hx ih

theorem both (m : TreeN) :
    J m ≤ ofQ (natCast (twoPow (s (s o))) : QStar) := by
    have h := total p c y hy m
    have hn : 𝟘 ≤ ofQ (δ m) := TreeR.ofQ_le_ofQ (eps_nonneg _)
    have hm : 𝟘 ≤ margin m := by
        rw [margin,ofQ_add]
        exact c109_add_nonneg hn hn
    have ht := TreeR.add_le_add (joint_mono p c y (TreeN.le_trans (grows m) (grows (offset m))))
        (c109_add_nonneg hm hm)
    rw [add_zero] at ht
    have he : margin o + margin o = ofQ (natCast (twoPow (s (s o))) : QStar) := by
        rw [margin,← ofQ_add,eps_zero,twoPow_succ,twoPow_succ,natCast_add,natCast_add,
            show twoPow o = TreeN.one from rfl,natCast_one]
    rw [← he]
    exact TreeR.le_trans ht h

theorem price (m : TreeN) :
    levelSum p (inlet c.g.second) m y ≤ ofQ (natCast (twoPow (s (s o))) : QStar) := by
    have h := TreeR.add_le_add_right (Q m y) (release_nonneg p g y m)
    rw [zero_add] at h
    exact TreeR.le_trans h (both p c y hy m)

theorem from_group (k n : TreeN) :
    J (offset (offset (k+n))) + (margin (k+n) + margin (k+n)) ≤
        J (offset (offset k)) + (margin k + margin k) := by
    induction n with
    | nil =>
        change J (offset (offset (k+o))) + (margin (k+o) + margin (k+o)) ≤ _
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have hm : margin (s (k+n)) + margin (s (k+n)) = margin (k+n) := by
            rw [margin,margin,eps_succ_add,← ofQ_add]
        change J (offset (offset (k+s n))) + (margin (k+s n) + margin (k+s n)) ≤ _
        rw [TreeN.add_succ,hm]
        have hx := TreeR.add_le_add_right (margin (k+n)) (group_bound p c y hy (k+n))
        rw [add_assoc] at hx
        exact TreeR.le_trans hx ih

theorem tail_joint (k m n : TreeN) (hm : offset (offset k) ≤ₚ m) :
    J n ≤ J m + (margin k + margin k) := by
    have hu : n ≤ₚ k+n := by
        rw [TreeN.add_comm]
        exact TreeN.le_add _ _
    have hl := TreeN.le_trans hu (TreeN.le_trans (grows (k+n)) (grows (offset (k+n))))
    have hn : 𝟘 ≤ ofQ (δ (k+n)) := TreeR.ofQ_le_ofQ (eps_nonneg _)
    have ht : 𝟘 ≤ margin (k+n) := by
        rw [margin,ofQ_add]
        exact c109_add_nonneg hn hn
    have hv := TreeR.add_le_add (joint_mono p c y hl) (c109_add_nonneg ht ht)
    rw [add_zero] at hv
    exact TreeR.le_trans (TreeR.le_trans hv (from_group p c y hy k n))
        (TreeR.add_le_add_right _ (joint_mono p c y hm))

theorem uniform_tail (k m n : TreeN) (hm : offset (offset (s (s k))) ≤ₚ m)
    (hn : m ≤ₚ n) :
    Q m y ≤ Q n y ∧ Q n y ≤ Q m y + ofQ (δ k) ∧ J n ≤ J m + ofQ (δ k) := by
    have h := tail_joint p c y hy (s (s k)) m n hm
    rw [margin,eps_succ_add,← ofQ_add,eps_succ_add] at h
    refine ⟨InfiniteMoment.monotone p c y hn,?_,h⟩
    have hr : R y m ≤ R y n := by
        obtain ⟨t,rfl⟩ := TreeN.exists_of_le hn
        clear hn h
        induction t with
        | nil =>
            change R y m ≤ R y (m+o)
            rw [TreeN.add_zero]
            exact TreeR.le_refl _
        | cons h t ih =>
            cases h
            have hz : 𝟘 ≤ occupation p g (m+t) y := omegaReal_square_nonneg _
            have ht := TreeR.add_le_add ih hz
            rw [add_zero] at ht
            change R y m ≤ R y (m+s t)
            rw [TreeN.add_succ,release_step]
            exact ht
    unfold joint at h
    have hu := TreeR.add_le_add_left (-R y m)
        (TreeR.le_trans (TreeR.add_le_add_right (Q n y) hr) h)
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,← add_assoc,neg_add_cancel,zero_add] at hu
    exact hu

end CNNA.Sparse
