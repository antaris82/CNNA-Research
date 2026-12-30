import Wold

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

theorem sum_add (f g : TreeN → R) (N : TreeN) :
        sumBelow (fun i => f i + g i) N = sumBelow f N + sumBelow g N := by
    induction N with
    | nil => exact (zero_add _).symm
    | cons c n ih => simp only [sumBelow,ih]
                     rw [add_add_add_comm]

theorem sum_minus (f : TreeN → R) (N : TreeN) :
        sumBelow (fun i => -f i) N = -sumBelow f N := by
    induction N with
    | nil => exact neg_zero.symm
    | cons c n ih => simp only [sumBelow,ih,neg_add]

theorem transpose_sum (f : TreeN → TreeN → R) (M N : TreeN) :
        sumBelow (fun i => sumBelow (f i) M) N =
            sumBelow (fun j => sumBelow (fun i => f i j) N) M := by
    induction N with
    | nil => exact (sum_zero _ (fun _ => rfl) M).symm
    | cons c n ih =>
        rw [sumBelow,ih,← sum_add]
        rfl

theorem layer_adjoint (L : Shift p) (x y : H p) (m n : TreeN) :
        B p x (L.layer m n y) = B p y (L.layer n m x) := by
    rw [L.layer_pair,L.layer_pair,omegaHaarCompletion_pair_comm,
        omegaHaarCompletion_pair_comm p (repeatMap L.T (s m) x)]

theorem transpose_cut (L : Shift p) (x y : H p) (M N : TreeN) :
        L.cut x y M N = -L.cut y x N M := by
    unfold cut
    rw [transpose_sum]
    rw [← sum_minus]
    apply congrArg (fun f => sumBelow f M)
    funext j
    rw [← sum_minus]
    apply congrArg (fun f => sumBelow f N)
    funext i
    rw [L.layer_adjoint,skew i j,TreeR.ofQ_neg,neg_mul]

structure Realization (L : Shift p) where
    up : Y p → Y p
    down : Y p → Y p
    up_eq : ∀ a, q p (up a) = L.S (q p a)
    down_eq : ∀ a, q p (down a) = L.T (q p a)

variable {L : Shift p}

namespace Realization

def accumulate (a : Y p) (f : TreeN → Y p) : TreeN → Y p
    | [] => omegaHaarNamedSum p a (omegaHaarNamedNeg p a)
    | _::n => omegaHaarNamedSum p (accumulate a f n) (f n)

theorem accumulate_pair (a : Y p) (f : TreeN → Y p) (y : H p) (n : TreeN) :
        B p y (q p (accumulate a f n)) = sumBelow (fun m => B p y (q p (f m))) n := by
    induction n with
    | nil =>
        change B p y (A p (q p a) (F p (q p a))) = 𝟘
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,add_neg_cancel]
    | cons c n ih =>
        change B p y (A p (q p (accumulate a f n)) (q p (f n))) = _
        rw [omegaHaarCompletion_pair_add_right,ih]
        rfl

theorem iterate_name (f : Y p → Y p) (g : H p → H p)
        (hf : ∀ a, q p (f a) = g (q p a)) (n : TreeN) (a : Y p) :
        q p (repeatMap f n a) = repeatMap g n (q p a) := by
    induction n with
    | nil => rfl
    | cons i n ih => rw [repeatMap,hf,ih,repeatMap]

def atom (P : Realization L) (a : Y p) (m n : TreeN) : Y p :=
    let b := repeatMap P.down n a
    repeatMap P.up m (omegaHaarNamedSum p b (omegaHaarNamedNeg p (P.up (P.down b))))

theorem atom_eq (P : Realization L) (a : Y p) (m n : TreeN) :
        q p (P.atom a m n) = L.layer m n (q p a) := by
    unfold atom layer W
    rw [iterate_name _ _ P.up_eq]
    change repeatMap L.S m (A p (q p (repeatMap P.down n a))
        (F p (q p (P.up (P.down (repeatMap P.down n a)))))) = _
    rw [P.up_eq,P.down_eq,iterate_name _ _ P.down_eq]

def squareCut (P : Realization L) (c : CSeq QStar) (a : Y p) (N : TreeN) : Y p :=
    omegaHaarNamedScale p c (accumulate a (fun n => accumulate a (fun m =>
        omegaHaarNamedScale p (constSeq (ffHistoryRawEntry m n)) (P.atom a m n)) N) N)

theorem scaled_pair (c : CSeq QStar) (a : Y p) (y : H p) :
        B p y (q p (omegaHaarNamedScale p c a)) = mkR c * B p y (q p a) :=
    omegaHaarCompletion_pair_scale_right p y (q p a) (mkR c)

theorem square_pair (P : Realization L) (c : CSeq QStar) (a : Y p) (y : H p) (N : TreeN) :
        B p y (q p (P.squareCut c a N)) = mkR c * L.cut y (q p a) N N := by
    unfold squareCut cut
    simp only [scaled_pair,accumulate_pair,P.atom_eq]
    rfl

end Realization
end CNNA.WordPolar.Shift
