import Phase3_0265.SparsePrice
import Phase3_0265.SparseSequence
import Phase3_0265.SecondMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.ClockCharge LocalStar.Rootless.PaperG.Dynamics
open CNNA.ClockInlet (inlet)
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (offset offset_succ grows mono)
open CNNA.SlowTrigger (width)
open CNNA.SecondMoment (moment moment_step weight)

namespace CNNA.ClockSquare

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "C" => ffO6LadderCount
local notation "T" => r181AlgebraRep
local notation "δ" => (eps : TreeN → QStar)
local notation "nq" => (natCast : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (y : V p)
local notation "g" => inlet c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => levelSum p g
local notation "R" => release p g
local notation "H" => moment p c y

def quadratic (a : FFLateralSite) (m : TreeN) :=
    E p (T p (clockCut p a m) y)

theorem quadratic_step (a : FFLateralSite) (j : TreeN) :
    quadratic p y a (s j) = quadratic p y a j + (C j*C j)*occupation p a j y := by
    let x := ffLateralOut p a j
    let v := T p (clockCut p a j) y
    have hz : B p x v = 𝟘 := by
        have h := r181AlgebraStar_adjoint p (clockCut p a j) x y
        rw [clockCut_star] at h
        unfold x at h
        rw [(clockCut_mode p a j j).1 (TreeN.le_refl j),omegaHaarCompletion_pair_zero_left] at h
        exact h.symm
    have hu := (omegaHaarCompletion_pair_comm p v x).trans hz
    rw [quadratic,clock_step,r181AlgebraAdd_rep,r181AlgebraScale_rep,clockCell_read,
        omegaHaarCompletion_scale_mul]
    change E p (omegaHaarCompletion_add p v (omegaHaarCompletion_scale p (C j * B p x y) x)) =
        E p v + (C j*C j)*(B p x y * B p x y)
    have hx : B p x x = 𝟙 := ff_o6_lateral_unit p a j
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hz,hu,hx,mul_zero,add_zero,zero_add,mul_one,
        omegaHaarCompletion_pair_self,mul_mul_mul_comm (C j)]

theorem operator_identity (m : TreeN) :
    H m = R y m + Q m y + Q m y + quadratic p y g m := by
    induction m with
    | nil =>
        change 𝟘 = 𝟘 + Q o y + Q o y + quadratic p y g o
        rw [levelSum,quadratic,clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right,
            ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,
            zero_add,zero_add,zero_add]
    | cons h j ih =>
        cases h
        have hq : weight j = (𝟙+C j) * (𝟙+C j) := by
            change ofQ ((𝟙 : QStar) + natCast j) * ofQ ((𝟙 : QStar) + natCast j) = _
            rw [ofQ_add,ofQ_one]
            rfl
        change H (s j) = R y (s j) + Q (s j) y + Q (s j) y + quadratic p y g (s j)
        rw [moment_step,ih,release_step,level_step,quadratic_step,hq]
        change _ + (𝟙+C j) * (𝟙+C j) * occupation p g j y = _
        simp only [right_distrib,left_distrib,one_mul,mul_one,add_assoc,add_comm,add_left_comm]

theorem monotone {l m : TreeN} (h : l ≤ₚ m) : H l ≤ H m := by
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction j with
    | nil =>
        change H l ≤ H (l+o)
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hn : 𝟘 ≤ weight (l+j) := omegaReal_square_nonneg _
        have hw := TreeR.mul_le_mul_of_nonneg_left hn (omegaReal_square_nonneg (B p (W (l+j)) y))
        rw [mul_zero] at hw
        change H l ≤ H (l+s j)
        rw [TreeN.add_succ,moment_step]
        have hb := TreeR.add_le_add ih hw
        rw [add_zero] at hb
        exact hb

variable (hy : Sparse.reads p c y)

include hy

theorem single (k i j : TreeN) (hi : i <ₚ twoPow k) (hj : j <ₚ twoPow (offset k+i)) :
    let a := offset k+i
    let m := offset a+j
    ofQ (δ (s k) * δ (s k)) ≤ weight m * (B p (W m) y * B p (W m) y) := by
    let a := offset k+i
    have hu : i * twoPow a + j <ₚ twoPow (k+a) := by
        have h := TreeN.mul_le_mul_right (twoPow a) (TreeN.succ_le_of_lt hi)
        rw [TreeN.succ_mul,TreeN.add_comm] at h
        rw [twoPow_add k a]
        exact TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left _ hj) h
    have hz : twoPow a ≤ₚ s (offset a+j) := by
        rw [← width,← TreeN.succ_add]
        exact TreeN.le_add _ _
    have hl := TrainMoment.lower_step (k+a) (i*twoPow a+j) hu
    have ht := TOField.mul_le_mul (natCast_nonneg (K := QStar) (twoPow a))
        (TOField.natCast_le hz) (eps_nonneg _) hl
    have he : nq (twoPow a) * δ (s (k+a)) = δ (s k) :=
        natCast_twoPow_mul_eps_add (s k) a
    rw [he] at ht
    have hn := eps_nonneg (K := QStar) (s k)
    have hh := TreeR.ofQ_le_ofQ (TOField.mul_le_mul hn ht hn ht)
    rw [mul_mul_mul_comm (nq (s (offset a+j))),ofQ_mul (_ * _) (_ * _),
        ofQ_mul,ofQ_mul,ofQ_mul,ofQ_mul] at hh
    dsimp only
    rw [hy k i j hi hj]
    exact hh

theorem slice (k i m : TreeN) (hi : i <ₚ twoPow k) (hm : m ≤ₚ twoPow (offset k+i)) :
    let a := offset k+i
    H (offset a) + C m * ofQ (δ (s k) * δ (s k)) ≤ H (offset a + m) := by
    dsimp only
    induction m with
    | nil =>
        change _ + ofQ (𝟘 : QStar) * _ ≤ H (offset (offset k+i)+o)
        rw [TreeN.add_zero,ofQ_zero,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        change _ + ofQ ((𝟙 : QStar)+natCast j) * _ ≤ H (offset (offset k+i)+s j)
        rw [TreeN.add_succ,moment_step,ofQ_add,ofQ_one,right_distrib,one_mul,
            add_comm (ofQ (δ (s k) * δ (s k))),← add_assoc]
        exact TreeR.add_le_add (ih (TreeN.le_of_lt hj)) (single p c y hy k i j hi hj)

theorem gain (k : TreeN) :
    H (offset (offset k)) + ofQ (δ (s (s o))) ≤ H (offset (offset (s k))) := by
    let a := offset k + offset k
    have hi : offset k <ₚ twoPow k := by
        rw [← width]
        exact TreeN.lt_succ_self _
    have hl : k+k ≤ₚ a := TreeN.le_trans (TreeN.add_le_add_right k (grows k))
        (TreeN.add_le_add_left (offset k) (grows k))
    have hb := slice p c y hy k (offset k) (twoPow (k+k)) hi (twoPow_le hl)
    have he : C (twoPow (k+k)) * ofQ (δ (s k)*δ (s k)) = ofQ (δ (s (s o))) := by
        rw [ffO6LadderCount,← ofQ_mul,twoPow_add,natCast_mul,mul_mul_mul_comm]
        have hv : nq (twoPow k) * δ (s k) = δ (s o) := natCast_twoPow_mul_eps_add (s o) k
        rw [hv,← eps_add]
        rfl
    dsimp only at hb
    rw [he] at hb
    have h1 := monotone p c y (mono (TreeN.le_add (offset k) (offset k)))
    have h2 : offset a + twoPow (k+k) ≤ₚ offset (offset (s k)) := by
        have h3 : s a = offset (s k) := by rw [offset_succ,← width k,TreeN.add_succ]
        rw [← h3,offset_succ]
        exact TreeN.add_le_add_left _ (twoPow_le hl)
    exact TreeR.le_trans (TreeR.add_le_add_right _ h1) (TreeR.le_trans hb (monotone p c y h2))

theorem accumulated (k : TreeN) :
    C k * ofQ (δ (s (s o))) ≤ H (offset (offset k)) := by
    induction k with
    | nil =>
        change ofQ (𝟘 : QStar) * _ ≤ (𝟘 : F)
        rw [ofQ_zero,zero_mul]
        exact TreeR.le_refl _
    | cons h k ih =>
        cases h
        change ofQ ((𝟙 : QStar)+natCast k) * _ ≤ H (offset (offset (s k)))
        rw [ofQ_add,ofQ_one,right_distrib,one_mul,add_comm]
        exact TreeR.le_trans (TreeR.add_le_add_right _ ih) (gain p c y hy k)

theorem divergence (a : F) : ∃ r : TreeN, ∀ m : TreeN, r ≤ₚ m → a < H m := by
    obtain ⟨n,hn⟩ := TreeR.archimedean a
    let l := n * twoPow (s (s o))
    have hh := accumulated p c y hy l
    have h : C l * ofQ (δ (s (s o))) = natR (K := QStar) n := by
        unfold l ffO6LadderCount natR
        rw [← ofQ_mul,natCast_mul,mul_assoc,natCast_twoPow_mul_eps,mul_one]
    rw [h] at hh
    exact ⟨offset (offset l),fun _ hm =>
        TreeR.lt_of_lt_of_le hn (TreeR.le_trans hh (monotone p c y hm))⟩

theorem operator_divergence (a : F) :
    ∃ r : TreeN, ∀ m : TreeN, r ≤ₚ m → a < E p (T p (clockCut p g m) y) := by
    let four := C (twoPow (s (s o)))
    let bound := four + four
    obtain ⟨r,hr⟩ := divergence p c y hy (bound + a)
    refine ⟨r,?_⟩
    intro m hm
    have hu := TreeR.add_le_add (Sparse.both p c y hy m) (Sparse.price p c y hy m)
    have hh : H m ≤ bound + quadratic p y g m := by
        rw [operator_identity]
        exact TreeR.add_le_add_right _ hu
    have he := TreeR.lt_of_lt_of_le (hr m hm) hh
    change TreeR.RPos ((bound + quadratic p y g m) + -(bound + a)) at he
    rw [CRing.add_sub_add_left] at he
    exact he

end CNNA.ClockSquare
