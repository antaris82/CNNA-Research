import PolarNested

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

theorem sub_nonneg {x y : R} (h : x ≤ y) : 𝟘 ≤ y + -x := by
    have hh := TreeR.add_le_add_right (-x) h
    rw [add_neg_cancel] at hh
    exact hh

theorem sub_order {x y : R} (h : 𝟘 ≤ x + -y) : y ≤ x := by
    have hh := TreeR.add_le_add_right y h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    exact hh

theorem energy_domination (x y : H p) (h : B p x y = energy x) : energy x ≤ energy y := by
    have hu := omegaHaarCompletion_pair_nonneg p (sub x y)
    unfold energy at h
    rw [energy_gap,omegaHaarCompletion_pair_comm p y x,h,add_neg_cancel,zero_add] at hu
    exact sub_order hu

theorem energy_pos (x : H p) : 𝟘 ≤ energy x := omegaHaarCompletion_pair_nonneg p x

theorem minus_le {x y : R} (h : x ≤ y) : -y ≤ -x := by
    have hu := TreeR.add_le_add_right (-x + -y) h
    rw [← add_assoc,add_neg_cancel,zero_add,add_comm (-x),← add_assoc,add_neg_cancel,zero_add] at hu
    exact hu

theorem remove_dup {x y : R} (h : x+x ≤ y+y) : x ≤ y := by
    have ht := sub_nonneg h
    rw [neg_add,add_add_add_comm] at ht
    exact sub_order (double_nonneg ht)

theorem bilinear_loss {a b d x y u v : R} (h : (u + -b) + (v + -b) ≤ (x + -a) + (y + -a))
        (hx : x ≤ u + d) (hy : y ≤ v + d) : a ≤ b + d := by
    have ht := TreeR.le_trans h (TreeR.add_le_add (TreeR.add_le_add_right _ hx)
        (TreeR.add_le_add_right _ hy))
    rw [add_add_add_comm,add_add_add_comm (u + d),add_add_add_comm u d v,
        add_assoc (u+v)] at ht
    have hs := TreeR.add_le_add_right (-(u+v)) ht
    rw [add_right_comm,add_neg_cancel,zero_add,add_right_comm (u+v),add_neg_cancel,zero_add,
        add_add_add_comm d d] at hs
    have hn := minus_le (remove_dup hs)
    rw [neg_add,neg_neg,neg_neg,add_comm] at hn
    rw [add_comm b d]
    exact le_gap hn

namespace Realization
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

def loss (P : Realization L) (c : CSeq QStar) (x : H p) (n : TreeN) :=
    energy x + -energy (P.op c n x)

structure Diagonal (P : Realization L) (c : CSeq QStar) where
    time : Y p → Y p → TreeN → TreeN
    law : ∀ a b k n, TreeN.PathLE (time a b k) n →
        energy (P.op c n (q p a)) ≤ energy (q p a) + ε k ∧
        energy (q p a) ≤ energy (P.op c n (q p a)) + ε k ∧
        energy (q p b) * P.loss c (q p a) n ≤ ε k * ε k

theorem op_sub (P : Realization L) (c : CSeq QStar) (n : TreeN) (x y : H p) :
        P.op c n (sub x y) = sub (P.op c n x) (P.op c n y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [P.op_skew,sub_left,sub_right,P.op_skew c n x,P.op_skew c n y,neg_add]

theorem op_neg (P : Realization L) (c : CSeq QStar) (n : TreeN) (x : H p) :
        P.op c n (F p x) = F p (P.op c n x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [P.op_skew,omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,P.op_skew c n x]

namespace Diagonal

theorem limit (d : Diagonal P c) (x : H p) :
        TreeR.ConvergesTo (fun m => energy (P.op c m x)) (energy x) := by
    induction x using Quotient.ind with
    | _ a =>
        intro k
        exact ⟨d.time a a k,fun n hn => ⟨(d.law _ _ _ n hn).1,(d.law _ _ _ n hn).2.1⟩⟩

end Diagonal

structure Recovers (P : Realization L) (c : CSeq QStar) : Prop where
    tends : ∀ x : H p, TreeR.ConvergesTo (fun m => energy (P.op c m x)) (energy x)

theorem Diagonal.recovers (d : Diagonal P c) : Recovers P c := ⟨d.limit⟩

namespace Recovers

theorem contraction_prefix (d : Recovers P c) (x : H p) (n : TreeN) :
        energy (P.op c n x) ≤ energy (L.initialPart x n) := by
    apply omegaConverges_ge_of_eventual_bound _ _ _ (d.tends (L.initialPart x n)) n
    intro m hm
    exact energy_domination _ _ (P.op_nested c x x n m hm)

theorem tail_loss (d : Recovers P c) (x : H p) (n : TreeN) :
        energy (L.tail x n) ≤ P.loss c x n := by
    have h := d.contraction_prefix x n
    rw [L.prefix_energy] at h
    have ht := TreeR.add_le_add_right (energy (L.tail x n)) h
    rw [add_assoc,neg_add_cancel,add_zero,add_comm] at ht
    have hu := TreeR.add_le_add_right (-energy (P.op c n x)) ht
    rw [add_assoc,add_neg_cancel,add_zero] at hu
    exact hu

theorem contraction (d : Recovers P c) (x : H p) (n : TreeN) :
        energy (P.op c n x) ≤ energy x :=
    sub_order (TreeR.le_trans (energy_pos _) (d.tail_loss x n))

end Recovers

namespace Diagonal

theorem diagonal_le (d : Diagonal P c) (x y : H p) (n : TreeN) (r : R)
        (hx : energy x ≤ energy (P.op c n x) + r)
        (hy : energy y ≤ energy (P.op c n y) + r) :
        B p x y ≤ B p (P.op c n x) (P.op c n y) + r := by
    have h := d.recovers.contraction (sub x y) n
    unfold energy at h
    rw [P.op_sub,energy_gap,energy_gap,omegaHaarCompletion_pair_comm p y x,
        omegaHaarCompletion_pair_comm p (P.op c n y) (P.op c n x)] at h
    exact bilinear_loss h hx hy

theorem diagonal_ge (d : Diagonal P c) (x y : H p) (n : TreeN) (r : R)
        (hx : energy x ≤ energy (P.op c n x) + r)
        (hy : energy y ≤ energy (P.op c n y) + r) :
        B p (P.op c n x) (P.op c n y) ≤ B p x y + r := by
    have hn (w : H p) : energy (F p w) = energy w := by
        rw [energy,omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
        rfl
    have ht := d.diagonal_le x (F p y) n r hx (by rw [hn,P.op_neg,hn]; exact hy)
    rw [P.op_neg,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right] at ht
    have hu := gap_le ht
    rw [neg_neg,add_comm] at hu
    exact le_gap hu

end Diagonal
end Realization
end CNNA.WordPolar.Shift
