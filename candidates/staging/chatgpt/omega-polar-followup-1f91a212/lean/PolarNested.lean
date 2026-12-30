import PolarProbes

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Shift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" => OmegaHaarNamedEnergyCauchy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "F" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_scale
local notation "q" => omegaHaarNamedEnergy_class
local notation "ε" => (fun n => (ofQ (eps n) : R))
variable {p : OmegaNode o}

open SComplex ListOps

def energy (x : H p) := B p x x

def tail (L : Shift p) (x : H p) (n : TreeN) :=
    repeatMap L.S n (repeatMap L.T n x)

def initialPart (L : Shift p) (x : H p) (n : TreeN) := sub x (L.tail x n)

theorem tail_pair (L : Shift p) (x y : H p) (n : TreeN) :
        B p y (L.tail x n) = B p (repeatMap L.T n y) (repeatMap L.T n x) :=
    L.pair_power _ _ _

theorem finite_prefix (L : Shift p) (x : H p) (n : TreeN) :
        repeatMap L.T n (L.initialPart x n) = omegaHaarCompletion_zero p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_comm,← L.pair_power,omegaHaarCompletion_pair_comm,
        initialPart,sub_right,L.tail_pair,L.powers_cancel,omegaHaarCompletion_pair_comm,
        L.pair_power,omegaHaarCompletion_pair_comm p (repeatMap L.T n x),add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem prefix_energy (L : Shift p) (x : H p) (n : TreeN) :
        energy (L.initialPart x n) = energy x + -energy (L.tail x n) := by
    unfold energy initialPart
    rw [energy_gap,omegaHaarCompletion_pair_comm p (L.tail x n) x,
        L.tail_pair x x,L.tail_pair x (L.tail x n)]
    unfold tail
    rw [L.powers_cancel,add_neg_cancel,add_zero]

theorem rise_zero (L : Shift p) (x : H p) (n m : TreeN) (hn : TreeN.PathLE n m)
        (h : repeatMap L.T n x = omegaHaarCompletion_zero p) :
        repeatMap L.T m x = omegaHaarCompletion_zero p := by
    induction m with
    | nil => cases hn; exact h
    | cons i m ih =>
        cases i
        rcases TreeN.lt_or_eq_or_gt n (s m) with hl | he | hr
        · rw [repeatMap,ih (TreeN.le_of_lt_succ hl),L.zero_down]
        · rw [he] at h
          exact h
        · exact False.elim (TreeN.not_lt_of_le hn hr)

theorem sum_freezes (f : TreeN → R) (n m : TreeN) (h : TreeN.PathLE n m)
        (hz : ∀ i, TreeN.PathLE n i → f i = 𝟘) : sumBelow f m = sumBelow f n := by
    induction m with
    | nil => cases h; rfl
    | cons i m ih =>
        cases i
        rcases TreeN.lt_or_eq_or_gt n (s m) with hl | he | hr
        · have hb := TreeN.le_of_lt_succ hl
          rw [sumBelow,ih hb,hz _ hb,add_zero]
        · rw [he]; rfl
        · exact False.elim (TreeN.not_lt_of_le h hr)

theorem right_freezes (L : Shift p) (x y : H p) (n m t : TreeN) (h : TreeN.PathLE n m)
        (hx : repeatMap L.T n x = omegaHaarCompletion_zero p) :
        L.cut y x t m = L.cut y x t n := by
    unfold cut
    apply sum_freezes _ _ _ h
    intro i hi
    apply sum_zero
    intro j
    rw [L.layer_pair,L.rise_zero x n i hi hx,L.rise_zero x n (s i) (TreeN.le_trans hi
        (TreeN.le_succ i)) hx,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,mul_zero]

theorem freezes (L : Shift p) (x y : H p) (n m : TreeN) (h : TreeN.PathLE n m)
        (hx : repeatMap L.T n x = omegaHaarCompletion_zero p)
        (hy : repeatMap L.T n y = omegaHaarCompletion_zero p) :
        L.cut y x m m = L.cut y x n n := by
    rw [L.right_freezes x y n m m h hx,L.transpose_cut,L.right_freezes y x n m n h hy,L.transpose_cut,
        neg_neg]

namespace Realization
variable {L : Shift p} (P : Realization L) (c : CSeq QStar)

def op (n : TreeN) : H p → H p :=
    Quotient.lift (fun a => P.V c a n) (by
        intro a b hab
        have h : q p a = q p b := Quotient.sound hab
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [V,V,P.square_pair,P.square_pair,h])

theorem op_pair (n : TreeN) (x y : H p) :
        B p y (P.op c n x) = mkR c * L.cut y x n n := by
    induction x using Quotient.ind with
    | _ a => exact P.square_pair c a y n

theorem op_skew (n : TreeN) (x y : H p) :
        B p y (P.op c n x) = -B p x (P.op c n y) := by
    rw [P.op_pair,P.op_pair,L.transpose_cut,mul_neg]

theorem op_finite (n : TreeN) (x : H p) :
        repeatMap L.T n (P.op c n x) = omegaHaarCompletion_zero p := by
    induction x using Quotient.ind with
    | _ a => exact P.finite_tail c a n

theorem op_prefix (n : TreeN) (x : H p) : P.op c n (L.initialPart x n) = P.op c n x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [P.op_skew,P.op_skew c n x,initialPart,sub_left,omegaHaarCompletion_pair_comm p
        (L.tail x n),L.tail_pair,P.op_finite,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

theorem op_nested (x y : H p) (n m : TreeN) (h : TreeN.PathLE n m) :
        B p (P.op c n x) (P.op c m (L.initialPart y n)) = B p (P.op c n x) (P.op c n y) := by
    rw [P.op_pair,L.freezes _ _ n m h (L.finite_prefix _ _) (P.op_finite _ _ _),
        ← P.op_pair,P.op_prefix]

theorem op_split (n m : TreeN) (x y : H p) (h : TreeN.PathLE n m) :
        B p (P.op c n x) (P.op c m y) = B p (P.op c n x) (P.op c n y) +
            B p (P.op c n x) (P.op c m (L.tail y n)) := by
    rw [← P.op_nested c x y n m h,P.op_skew c m y,P.op_skew c m (L.initialPart y n),
        P.op_skew c m (L.tail y n),initialPart,sub_left,neg_add,neg_neg,add_assoc,add_neg_cancel,add_zero]

end Realization
end CNNA.WordPolar.Shift
