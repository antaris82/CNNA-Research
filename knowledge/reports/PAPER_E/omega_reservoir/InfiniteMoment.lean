import InfiniteBlocks
import TrainMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.ClockCharge
open CNNA.ClockInlet (inlet)
open CNNA.SixArm (Site)
open CNNA.WeakTrain (train)
open CNNA.InfiniteBlocks (offset offset_succ)

namespace CNNA.InfiniteMoment

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => ffO6LadderCount
local notation "four" => s (s (s (s o)))
local notation "coin" => ofQ (eps four : QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (y : V p)
local notation "g" => inlet c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => levelSum p g

theorem monotone {n m : TreeN} (h : n ≤ₚ m) : Q n y ≤ Q m y := by
    obtain ⟨r,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction r with
    | nil =>
        change Q n y ≤ Q (n+o) y
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hn : 𝟘 ≤ C (n+j) := TreeR.ofQ_le_ofQ (natCast_nonneg _)
        have hq : 𝟘 ≤ occupation p g (n+j) y := omegaReal_square_nonneg _
        have aux := TreeR.mul_le_mul_of_nonneg_left hn hq
        rw [mul_zero] at aux
        have hh := TreeR.add_le_add ih aux
        rw [add_zero] at hh
        change Q n y ≤ Q (n+s j) y
        rw [TreeN.add_succ,level_step]
        exact hh

theorem before (d n : TreeN) (f : TreeN → F) (m : TreeN) (hm : m ≤ₚ d) :
    Q m (train p c d f n) = 𝟘 := by
    induction m with
    | nil =>
        change Q o _ = _
        rw [levelSum,clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right]
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have hz : occupation p g j (train p c d f n) = 𝟘 := by
            change B p (W j) _ * B p (W j) _ = _
            rw [WeakTrain.outside p c d f n _ (Or.inl hj),zero_mul]
        change Q (s j) _ = _
        rw [level_step,hz,mul_zero,add_zero,ih (TreeN.le_of_lt hj)]

theorem extract (d n : TreeN) (f : TreeN → F)
    (hy : ∀ j, j <ₚ n → B p (W (d+j)) y = f j) (m : TreeN) (hm : m ≤ₚ n) :
    Q (d+m) y = Q d y + Q (d+m) (train p c d f n) := by
    induction m with
    | nil =>
        change Q (d+o) y = Q d y + Q (d+o) _
        rw [TreeN.add_zero,before p c d n f d (TreeN.le_refl _),add_zero]
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have hz : occupation p g (d+j) y = occupation p g (d+j) (train p c d f n) := by
            change B p (W (d+j)) y * B p (W (d+j)) y =
                B p (W (d+j)) _ * B p (W (d+j)) _
            rw [hy j hj,WeakTrain.inside p c d f n j hj]
        change Q (d+s j) y = Q d y + Q (d+s j) _
        rw [TreeN.add_succ,level_step,level_step p g _ (train _ _ _ _ _),
            hz,ih (TreeN.le_of_lt hj),add_assoc]

variable (hy : ∀ k j : TreeN, j <ₚ twoPow k →
    omegaHaarCompletion_pair p (ffLateralIn p c.g.second (offset k+j)) y = SmallTurns.step k j)

include hy

theorem gain (l : TreeN) :
    Q (offset (s l)) y + coin ≤ Q (offset (s (s l))) y := by
    rw [offset_succ (s l),
        extract p c y (offset (s l)) (twoPow (s l)) _ (hy (s l)) _ (TreeN.le_refl _)]
    exact TreeR.add_le_add_left _ (TrainMoment.lower p c (offset (s l)) l)

theorem accumulated (n : TreeN) :
    C n * coin ≤ Q (offset (s n)) y := by
    induction n with
    | nil =>
        change ofQ (𝟘 : QStar) * coin ≤ _
        rw [ofQ_zero,zero_mul]
        exact level_nonneg _ _ _ _
    | cons h n ih =>
        cases h
        change ofQ ((𝟙 : QStar) + natCast n) * coin ≤ Q (offset (s (s n))) y
        rw [ofQ_add,ofQ_one,right_distrib,one_mul,add_comm]
        exact TreeR.le_trans (TreeR.add_le_add_right _ ih) (gain p c y hy n)

theorem divergence (a : F) : ∃ r : TreeN, ∀ m : TreeN, r ≤ₚ m → a < Q m y := by
    obtain ⟨n,hn⟩ := TreeR.archimedean a
    let l := n * twoPow four
    have hh := accumulated p c y hy l
    have h : C l * coin = natR (K := QStar) n := by
        unfold l ffO6LadderCount natR
        rw [← ofQ_mul,natCast_mul,mul_assoc,natCast_twoPow_mul_eps,mul_one]
    rw [h] at hh
    exact ⟨offset (s l),fun _ hm =>
        TreeR.lt_of_lt_of_le hn (TreeR.le_trans hh (monotone p c y hm))⟩

end CNNA.InfiniteMoment
