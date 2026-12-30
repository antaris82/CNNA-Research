import PolarDiagonal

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

namespace Realization
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

def Within (x y r : R) : Prop := x ≤ y+r ∧ y ≤ x+r

theorem add_error {x y t : R} {k : TreeN} (h : Within x y (ε (s k))) (ht : t*t ≤ ε (s k)*ε (s k)) :
        Within (x+t) y (ε k) := by
    have hu := r67C_le_of_sq_le t _ (eps_pos_le _) ht
    have hl := r67C_le_of_sq_le (-t) _ (eps_pos_le (s k)) (by rw [neg_mul_neg]; exact ht)
    constructor
    · have h' := TreeR.add_le_add h.1 hu
      rw [add_assoc,twice] at h'
      exact h'
    · have h' := TreeR.add_le_add h.2 hl
      rw [add_assoc,twice] at h'
      have h'' := TreeR.add_le_add_right t h'
      rw [add_assoc y,neg_add_cancel,add_zero,add_right_comm] at h''
      exact h''

namespace Recovers

theorem cross_loss (d : Recovers P c) (x y : H p) (n m : TreeN) :
        B p (P.op c n x) (P.op c m (L.tail y n)) * B p (P.op c n x) (P.op c m (L.tail y n)) ≤
            energy x * P.loss c y n := by
    have h := r61C_haarPair_cauchySchwarz p (P.op c n x) (P.op c m (L.tail y n))
    have ht := TreeR.le_trans (d.contraction (L.tail y n) m) (d.tail_loss y n)
    have h' := TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (energy_pos _) ht)
    have hn := TreeR.le_trans (energy_pos _) (d.tail_loss y n)
    refine TreeR.le_trans h' ?_
    rw [mul_comm,mul_comm (energy x)]
    exact TreeR.mul_le_mul_of_nonneg_left hn (d.contraction x n)

end Recovers

namespace Diagonal

theorem ordered (d : Diagonal P c) (a b : Y p) (k n m : TreeN)
        (ha : TreeN.PathLE (d.time a b (s k)) n)
        (hb : TreeN.PathLE (d.time b a (s k)) n) (h : TreeN.PathLE n m) :
        Within (B p (P.op c n (q p a)) (P.op c m (q p b))) (B p (q p a) (q p b)) (ε k) := by
    rw [P.op_split c _ _ _ _ h]
    have hx := (d.law _ _ _ n ha).2.1
    have hy := (d.law _ _ _ n hb).2.1
    exact add_error ⟨d.diagonal_ge _ _ _ _ hx hy,d.diagonal_le _ _ _ _ hx hy⟩
        (TreeR.le_trans (d.recovers.cross_loss _ _ _ _) (d.law _ _ _ n hb).2.2)

def gram (d : Diagonal P c) : Gram P c where
    time := fun a b k => TreeN.maxN (d.time a b (s k)) (d.time b a (s k))
    bounds := by
        intro a b k n m hn hm
        rcases TreeN.lt_or_eq_or_gt n m with hl | he | hr
        · exact d.ordered a b k n m (TreeN.le_of_maxN_le_left hn)
              (TreeN.le_of_maxN_le_right hn) (TreeN.le_of_lt hl)
        · rw [he]
          exact d.ordered a b k m m (TreeN.le_of_maxN_le_left hm)
              (TreeN.le_of_maxN_le_right hm) (TreeN.le_refl _)
        · rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_comm p (q p a)]
          exact d.ordered b a k m n (TreeN.le_of_maxN_le_right hm)
              (TreeN.le_of_maxN_le_left hm) (TreeN.le_of_lt hr)

theorem polar (d : Diagonal P c) (hc : 𝟘 ≤ mkR c) :
        ∃ J M : H p → H p,
            (∀ x y, J (A p x y) = A p (J x) (J y)) ∧
            (∀ r x, J (D p r x) = D p r (J x)) ∧
            (∀ x, J (J x) = F p x) ∧
            (∀ x y, B p (J x) (J y) = B p x y) ∧
            (∀ x y, B p y (J x) = -B p x (J y)) ∧
            (∀ x, J (L.K x) = L.K (J x)) ∧
            (∀ x, J (M x) = L.K x) ∧
            (∀ x y, B p y (M x) = B p x (M y)) ∧
            (∀ x, 𝟘 ≤ B p x (M x)) ∧
            (∀ x, M (M x) = F p (L.K (L.K x))) :=
    ⟨d.gram.J,d.gram.magnitude,d.gram.additive,d.gram.homogeneous,d.gram.polar hc⟩

end Diagonal

structure ScalarData (P : Realization L) (c : CSeq QStar) where
    size : Y p → TreeN
    bound : ∀ a, energy (q p a) * ε (size a) ≤ 𝟙
    time : Y p → TreeN → TreeN
    recovers : ∀ a k n, TreeN.PathLE (time a k) n →
        Within (energy (P.op c n (q p a))) (energy (q p a)) (ε k)

theorem scaled_eps (i k : TreeN) : ε (i+(k+k)) = ε i * (ε k*ε k) := by
    simp only [eps_add,TreeR.ofQ_mul]

def ScalarData.diagonal (d : ScalarData P c) : Diagonal P c where
    time := fun a b k => d.time a (d.size b+(k+k))
    law := by
        intro a b k n hn
        have h := d.recovers a (d.size b+(k+k)) n hn
        have hi : ε (d.size b+(k+k)) ≤ ε k := by
            rw [TreeN.add_comm (d.size b)]
            exact TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_add k k) (TreeN.le_add _ _)))
        refine ⟨TreeR.le_trans h.1 (TreeR.add_le_add_left _ hi),
            TreeR.le_trans h.2 (TreeR.add_le_add_left _ hi),?_⟩
        have hh := TreeR.mul_le_mul_of_nonneg_left (energy_pos (q p b)) (gap_le h.2)
        rw [scaled_eps,← mul_assoc,mul_comm (energy _ * _)] at hh
        have hp := TreeR.mul_le_mul_of_nonneg_left (mul_nn (eps_pos_le k) (eps_pos_le k)) (d.bound b)
        rw [mul_one] at hp
        exact TreeR.le_trans hh hp

end Realization
end CNNA.WordPolar.Shift
