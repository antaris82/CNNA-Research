import PolarSearch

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

theorem compare_future {u v t : R} (h : 𝟘 ≤ (u + -(u+t)) + (v + -(u+t))) :
        u ≤ v + (-t + -t) := by
    rw [neg_add,← add_assoc u,add_neg_cancel,zero_add,← add_assoc v,add_right_comm v,← add_assoc,
        add_left_comm (-t) v] at h
    exact sub_order h

namespace Recovers

theorem future (d : Recovers P c) (x : H p) (k n m : TreeN) (hn : TreeN.PathLE n m)
        (hs : energy x ≤ energy (P.op c n x) + ε (s k))
        (ht : energy x * P.loss c x n ≤ ε (s (s k)) * ε (s (s k))) :
        Within (energy (P.op c m x)) (energy x) (ε k) := by
    let t := B p (P.op c n x) (P.op c m (L.tail x n))
    have hv : -t ≤ ε (s (s k)) := by
        apply r67C_le_of_sq_le _ _ (eps_pos_le _)
        rw [neg_mul_neg]
        exact TreeR.le_trans (d.cross_loss _ _ _ _) ht
    have hu := omegaHaarCompletion_pair_nonneg p (sub (P.op c n x) (P.op c m x))
    rw [energy_gap,omegaHaarCompletion_pair_comm p (P.op c m x) (P.op c n x),
        P.op_split c _ _ _ _ hn] at hu
    have hw := TreeR.le_trans (compare_future hu) (TreeR.add_le_add_left _ (TreeR.add_le_add hv hv))
    rw [twice] at hw
    have h := TreeR.le_trans hs (TreeR.add_le_add_right _ hw)
    rw [add_assoc,twice] at h
    refine ⟨TreeR.le_trans (d.contraction x m) ?_,h⟩
    have hr := TreeR.add_le_add_left (energy x) (eps_pos_le k)
    rw [add_zero] at hr
    exact hr

def target (a : Y p) (k : TreeN) := sizeIndex a + (s (s k) + s (s k))

theorem all_later (d : Recovers P c) (a : Y p) (k m : TreeN)
        (h : TreeN.PathLE (d.firstCut a (target a k)) m) :
        Within (energy (P.op c m (q p a))) (energy (q p a)) (ε k) := by
    have hc := d.firstCut_bound a (target a k)
    apply d.future _ k _ m h
    · have hsmall : ε (target a k) ≤ ε (s k) := by
        unfold target
        rw [TreeN.add_comm (sizeIndex a)]
        exact TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_succ (s k))
            (TreeN.le_trans (TreeN.le_add _ _) (TreeN.le_add _ _))))
      exact TreeR.le_trans hc (TreeR.add_le_add_left _ hsmall)
    · have ht := TreeR.mul_le_mul_of_nonneg_left (energy_pos (q p a)) (gap_le hc)
      unfold target at ht
      rw [scaled_eps,← mul_assoc,mul_comm (energy _ * _)] at ht
      have hp := TreeR.mul_le_mul_of_nonneg_left (mul_nn (eps_pos_le (s (s k))) (eps_pos_le (s (s k))))
        (sizeIndex_bound a)
      rw [mul_one] at hp
      exact TreeR.le_trans ht hp

def scalarData (d : Recovers P c) : ScalarData P c where
    size := sizeIndex
    bound := sizeIndex_bound
    time := fun a k => d.firstCut a (target a k)
    recovers := d.all_later

end Recovers

theorem Recovers.polar (d : Recovers P c) (hc : 𝟘 ≤ mkR c) :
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
    d.scalarData.diagonal.polar hc

end Realization
end CNNA.WordPolar.Shift
