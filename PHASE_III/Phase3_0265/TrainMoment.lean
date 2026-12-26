import Phase3_0264.ClockInlet
import Phase3_0265.WeakTrain
import Phase3_0265.SmallTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.ClockCharge
open CNNA.ClockInlet (inlet)
open CNNA.SixArm (Site)
open CNNA.WeakTrain (train)
open CNNA.SmallTurns (step point divisor)

namespace CNNA.TrainMoment

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "C" => ffO6LadderCount
local notation "nq" => (natCast : TreeN → QStar)
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site)
local notation "g" => inlet c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => levelSum p g

theorem upper_cut (a : FFLateralSite) (x : V p) (L m : TreeN) (hm : m ≤ₚ L) :
    levelSum p a m x ≤ C L * release p a x m := by
    induction m with
    | nil =>
        change levelSum p a o x ≤ C L * 𝟘
        rw [levelSum,clock_zero,r181AlgebraZero_rep,omegaHaarCompletion_pair_zero_right,mul_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hj := TreeN.le_of_lt (TreeN.lt_of_succ_le hm)
        have hn : C j ≤ C L := TreeR.ofQ_le_ofQ (TOField.natCast_le hj)
        have hp : 𝟘 ≤ occupation p a j x := omegaReal_square_nonneg _
        have hh := TreeR.mul_le_mul_of_nonneg_left hp hn
        rw [mul_comm _ (C j),mul_comm _ (C L)] at hh
        change levelSum p a (s j) x ≤ C L * release p a x (s j)
        rw [level_step,release_step,left_distrib]
        exact TreeR.add_le_add (ih hj) hh

theorem norm_bound (d k : TreeN) :
    E p (train p c d (step k) (twoPow k)) ≤ ofQ (δ k) := by
    have h := WeakTrain.budget p c d (step k) k (SmallTurns.cost k) (twoPow k)
    rw [← mul_assoc,natCast_twoPow_mul_eps,one_mul] at h
    exact h

theorem upper (d k : TreeN) :
    Q (d+twoPow k) (train p c d (step k) (twoPow k)) ≤ C (d+twoPow k) * ofQ (δ k) := by
    have hn : 𝟘 ≤ C (d+twoPow k) := TreeR.ofQ_le_ofQ (natCast_nonneg _)
    have h := release_budget p g (train p c d (step k) (twoPow k)) (d+twoPow k)
    exact TreeR.le_trans (upper_cut p g _ _ _ (TreeN.le_refl _))
        (TreeR.mul_le_mul_of_nonneg_left hn
            (TreeR.le_trans h.1 (TreeR.le_trans h.2 (norm_bound p c d k))))

theorem lower_step (k j : TreeN) (hj : j <ₚ twoPow k) :
    δ (s k) ≤ δ k * inv (divisor k j) := by
    have bound (u : TreeN) (hu : u ≤ₚ twoPow k) : point k u ≤ 𝟙 := by
        have ht := TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) k)
            (TOField.natCast_le hu)
        rw [natCast_twoPow_mul_eps] at ht
        exact ht
    have hn (u : TreeN) : 𝟘 ≤ point k u :=
        TOField.mul_nonneg (natCast_nonneg u) (eps_nonneg k)
    have h := TOField.mul_le_mul (hn j) (bound _ (TreeN.le_of_lt hj))
        (hn (s j)) (bound _ (TreeN.succ_le_of_lt hj))
    rw [one_mul] at h
    have hh : divisor k j ≤ 𝟙 + 𝟙 := TOField.add_le_add_left _ h
    have hi := TOField.inv_le_inv (SmallTurns.divisor_pos k j) hh
    have hm := TOField.mul_le_mul_of_nonneg_left (eps_nonneg k) hi
    have he : δ k * inv (𝟙 + 𝟙) = δ (s k) := by
        have ht : 𝟙 + 𝟙 ≠ (𝟘 : QStar) := LocalStar.ne_zero_of_pos
            (TOField.lt_of_lt_of_le (SmallTurns.divisor_pos k j) hh)
        rw [← eps_succ_add k,← show (𝟙+𝟙) * δ (s k) = δ (s k)+δ (s k) by
            rw [right_distrib,one_mul],mul_comm _ (δ (s k)),mul_assoc,mul_inv_cancel' ht,mul_one]
    rw [he] at hm
    exact hm

theorem lower_term (d k j m : TreeN) (hj : j <ₚ twoPow k) (hm : m ≤ₚ d+j) :
    ofQ (nq m * (δ (s k) * δ (s k))) ≤
        C (d+j) * occupation p g (d+j) (train p c d (step k) (twoPow k)) := by
    have hh : occupation p g (d+j) (train p c d (step k) (twoPow k)) =
        step k j * step k j := by
        change B p (W (d+j)) _ * B p (W (d+j)) _ = _
        rw [WeakTrain.inside p c d (step k) (twoPow k) j hj]
    rw [hh,SmallTurns.step,ffO6LadderCount,← ofQ_mul,← ofQ_mul]
    have hn := eps_nonneg (K := QStar) (s k)
    have he := lower_step k j hj
    exact TreeR.ofQ_le_ofQ (TOField.mul_le_mul (natCast_nonneg m) (natCast_le hm)
        (TOField.mul_nonneg hn hn) (TOField.mul_le_mul hn he hn he))

theorem lower_block (d k m n : TreeN) (hn : m+n ≤ₚ twoPow k) :
    ofQ (nq n * (nq (d+m) * (δ (s k) * δ (s k)))) ≤
        Q (d+(m+n)) (train p c d (step k) (twoPow k)) := by
    induction n with
    | nil =>
        change ofQ ((𝟘 : QStar) * _) ≤ _
        rw [zero_mul,ofQ_zero]
        exact level_nonneg _ _ _ _
    | cons h n ih =>
        cases h
        change m+s n ≤ₚ twoPow k at hn
        rw [TreeN.add_succ] at hn
        have hj := TreeN.lt_of_succ_le hn
        have hm : d+m ≤ₚ d+(m+n) := TreeN.add_le_add_left d (TreeN.le_add m n)
        change ofQ ((𝟙+nq n) * _) ≤ Q (d+(m+s n)) _
        rw [right_distrib,one_mul,add_comm,ofQ_add,TreeN.add_succ,TreeN.add_succ,level_step]
        exact TreeR.add_le_add (ih (TreeN.le_of_lt hj)) (lower_term p c d k (m+n) (d+m) hj hm)

theorem lower (d l : TreeN) :
    ofQ (δ (s (s (s i)))) ≤ Q (d+twoPow (s l)) (train p c d (step (s l)) (twoPow (s l))) := by
    let m := twoPow l
    have h := lower_block p c d (s l) m m (TreeN.le_refl _)
    have hm : m ≤ₚ d+m := by
        rw [TreeN.add_comm]
        exact TreeN.le_add _ _
    let a := δ (s (s l))
    have ha : 𝟘 ≤ a := eps_nonneg _
    have ht := TOField.mul_le_mul_of_nonneg_left (natCast_nonneg (K := QStar) m)
        (TOField.mul_le_mul_of_nonneg_right (TOField.mul_nonneg ha ha) (TOField.natCast_le hm))
    have he : nq m * a = δ (s i) := natCast_twoPow_mul_eps_add (s i) l
    rw [← mul_assoc,mul_mul_mul_comm (nq m) (nq m),he,← eps_add] at ht
    exact TreeR.le_trans (TreeR.ofQ_le_ofQ ht) h

theorem settled (d n : TreeN) (f : TreeN → F) (m : TreeN) (hm : d+n ≤ₚ m) :
    Q m (train p c d f n) = Q (d+n) (train p c d f n) := by
    obtain ⟨r,rfl⟩ := TreeN.exists_of_le hm
    clear hm
    induction r with
    | nil =>
        change Q (d+n+o) _ = _
        rw [TreeN.add_zero]
    | cons h j ih =>
        cases h
        have hz : occupation p g (d+n+j) (train p c d f n) = 𝟘 := by
            change B p (W (d+n+j)) _ * B p (W (d+n+j)) _ = _
            rw [WeakTrain.outside p c d f n _ (Or.inr (TreeN.le_add (d+n) j)),zero_mul]
        change Q (d+n+s j) _ = _
        rw [TreeN.add_succ,level_step,hz,mul_zero,add_zero,ih]

theorem local_bound (d k m : TreeN) :
    Q m (train p c d (step k) (twoPow k)) ≤ C m * ofQ (δ k) := by
    have hn : 𝟘 ≤ C m := TreeR.ofQ_le_ofQ (natCast_nonneg _)
    have h := release_budget p g (train p c d (step k) (twoPow k)) m
    exact TreeR.le_trans (upper_cut p g _ _ _ (TreeN.le_refl _))
        (TreeR.mul_le_mul_of_nonneg_left hn
            (TreeR.le_trans h.1 (TreeR.le_trans h.2 (norm_bound p c d k))))

theorem all_cuts (d k m : TreeN) :
    Q m (train p c d (step k) (twoPow k)) ≤ C (d+twoPow k) * ofQ (δ k) := by
    rcases TreeN.le_or_lt m (d+twoPow k) with hm|hm
    · have h := release_budget p g (train p c d (step k) (twoPow k)) m
      have hn : 𝟘 ≤ C (d+twoPow k) := TreeR.ofQ_le_ofQ (natCast_nonneg _)
      exact TreeR.le_trans (upper_cut p g _ _ _ hm) (TreeR.mul_le_mul_of_nonneg_left hn
          (TreeR.le_trans h.1 (TreeR.le_trans h.2 (norm_bound p c d k))))
    · rw [settled p c d _ _ m (TreeN.le_of_lt hm)]
      exact upper p c d k

theorem fixed_cut_small (d m r k : TreeN) (hk : r+m ≤ₚ k) :
    Q m (train p c d (step k) (twoPow k)) ≤ ofQ (δ r) := by
    have h := TOField.mul_le_mul (natCast_nonneg (K := QStar) m)
        (natCast_le (TreeN.le_of_lt (lt_twoPow m))) (eps_nonneg k) (eps_le_eps hk)
    rw [natCast_twoPow_mul_eps_add] at h
    have hh := local_bound p c d k m
    rw [ffO6LadderCount,← ofQ_mul] at hh
    exact TreeR.le_trans hh (TreeR.ofQ_le_ofQ h)

theorem spread (l m : TreeN) (hm : twoPow (s l) ≤ₚ m) :
    let x := train p c o (step (s l)) (twoPow (s l))
    E p x ≤ ofQ (δ (s l)) ∧ ofQ (δ (s (s (s i)))) ≤ Q m x ∧ Q m x ≤ 𝟙 := by
    dsimp only
    have h := upper p c o (s l)
    rw [ffO6LadderCount,TreeN.zero_add,← ofQ_mul,natCast_twoPow_mul_eps,ofQ_one] at h
    rw [settled p c o (twoPow (s l)) (step (s l)) m hm]
    exact ⟨norm_bound p c o _,lower p c o l,h⟩

end CNNA.TrainMoment

namespace CNNA.InfiniteBlocks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE

def offset : TreeN → TreeN
    | [] => o
    | _ :: k => offset k + twoPow k

theorem offset_succ (k : TreeN) : offset (s k) = offset k + twoPow k := rfl

theorem mono {i j : TreeN} (h : i ≤ₚ j) : offset i ≤ₚ offset j := by
    obtain ⟨m,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction m with
    | nil =>
        change offset i ≤ₚ offset (i+o)
        rw [TreeN.add_zero]
        exact TreeN.le_refl _
    | cons h m ih =>
        cases h
        change offset i ≤ₚ offset (i+s m)
        rw [TreeN.add_succ,offset_succ]
        exact TreeN.le_trans ih (TreeN.le_add _ _)

end CNNA.InfiniteBlocks

namespace CNNA.InfiniteMoment

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => ffO6LadderCount
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : N) (c : Site) (y : V p)
local notation "g" => inlet c.g.second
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

end CNNA.InfiniteMoment
